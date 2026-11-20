// The .bendx frontend, inside the compiler.
//
// It parses the surface docs/API.md shows and prints Bend text, then hands that
// text to the ordinary parser: the checker, the proofs and every backend are
// the real ones. The only thing it adds is `line`, the source line of every
// printed line, so a diagnostic points at the .bendx the author wrote.
//
// ponytail: the style vocabulary is a table here, and the printed .bend is the
// stable interface. Writing Book/HTerm nodes by hand would mean re-implementing
// the parser's elaboration (de Bruijn indices, layouts, quantities) to save a
// string join.

import * as fs from "node:fs";
import * as path from "node:path";

type Field = { name: string; type: string };
type TypeDecl = { name: string; fields: Field[]; ctors: string[]; at: number };
type Component = { name: string; props: string | null; body: Node; at: number };
type Import = { path: string; names: string[] | null; alias: string | null };
// A class is a named list of atomic style calls: one call, one Style field. It
// is a compile-time name, never a value, so it lowers to nothing by itself.
type ClassDecl = { name: string; calls: StyleCall[]; at: number };
type Node =
  | { kind: "text"; parts: (string | { expr: string; at: number })[]; at: number }
  | { kind: "element"; tag: string; attrs: Attr[]; children: Node[]; at: number }
  // `for (photo, i) in photos { <Thumb photo={photo} /> }`: one element per
  // item, lowered to a recursive def because a closure cannot capture.
  | { kind: "for"; item: string; index: string; list: string; body: Node; at: number };
type Attr = { name: string; value: string | { style: StyleCall[] } | { expr: string } | { classes: string[] }; at: number; end: number };
type StyleCall = { fn: string; value: { nat: number } | { hex: number } | { pads: number[] }; at: number };
type File = { imports: Import[]; types: TypeDecl[]; classes: ClassDecl[]; components: Component[] };
type Out = { text: string; line: number[]; map: { gen: number; src: number }[] };

const STYLE_FIELDS = ["fontSize", "color", "pad", "gap", "bg"] as const;
type StyleField = (typeof STYLE_FIELDS)[number];
const STYLE_TAKEN: Record<StyleField, "nat" | "hex"> = {
  fontSize: "nat",
  color: "hex",
  pad: "nat",
  gap: "nat",
  bg: "hex",
};

class BendxError extends Error {}

const fail = (what: string, at: number, src: string): never => {
  const line = line_of(src, at);
  throw new BendxError(`${what} (line ${line})`);
};

const line_starts = (src: string): number[] => {
  const out = [0];
  for (let i = 0; i < src.length; i += 1) if (src[i] === "\n") out.push(i + 1);
  return out;
};

const line_of = (src: string, at: number): number => {
  const starts = line_starts(src);
  let lo = 0;
  let hi = starts.length - 1;
  while (lo < hi) {
    const mid = Math.ceil((lo + hi) / 2);
    if (starts[mid]! <= at) lo = mid;
    else hi = mid - 1;
  }
  return lo + 1;
};

type Tok = { kind: "word" | "string" | "number" | "hex" | "punct"; text: string; at: number };

const tokenize = (src: string, base: number): Tok[] => {
  const out: Tok[] = [];
  let i = 0;
  const isWord = (c: string) => /[A-Za-z0-9_.]/.test(c);
  while (i < src.length) {
    const c = src[i]!;
    if (/\s/.test(c)) {
      i += 1;
    } else if (c === "/" && src[i + 1] === "/") {
      while (i < src.length && src[i] !== "\n") i += 1;
    } else if (c === '"') {
      let text = "";
      const at = base + i;
      i += 1;
      while (i < src.length && src[i] !== '"') {
        if (src[i] === "\\") {
          text += src[i + 1] === '"' ? '"' : src[i + 1] === "n" ? "\n" : src[i + 1];
          i += 2;
        } else {
          text += src[i]!;
          i += 1;
        }
      }
      i += 1;
      out.push({ kind: "string", text, at });
    } else if (c === "#") {
      let text = "#";
      const at = base + i;
      i += 1;
      while (i < src.length && /[0-9a-fA-F]/.test(src[i]!)) {
        text += src[i]!;
        i += 1;
      }
      out.push({ kind: "hex", text, at });
    } else if (isWord(c)) {
      let text = "";
      const at = base + i;
      while (i < src.length && isWord(src[i]!)) {
        text += src[i]!;
        i += 1;
      }
      out.push({ kind: /^[0-9]/.test(text) ? "number" : "word", text, at });
    } else {
      out.push({ kind: "punct", text: c, at: base + i });
      i += 1;
    }
  }
  return out;
};

class Jsx {
  private at = 0;
  // `end` is where the body's source stops: a text run at the root of a
  // component has no closing tag to stop it, so the body's end does.
  constructor(private toks: Tok[], private src: string, private end: number) {}

  private peek(): Tok | undefined {
    return this.toks[this.at];
  }
  // The token after the next one: `style` needs to look inside `{ … }` before
  // deciding whether it is a list of calls or one expression.
  private peek2(): string | undefined {
    return this.toks[this.at + 1]?.text;
  }
  private take(text?: string): Tok {
    const t = this.toks[this.at];
    if (!t) fail("unexpected end of the body", this.toks[this.toks.length - 1]?.at ?? 0, this.src);
    if (text !== undefined && t!.text !== text) {
      fail(`expected "${text}", got "${t!.text}"`, t!.at, this.src);
    }
    this.at += 1;
    return t!;
  }
  private is(text: string): boolean {
    return this.peek()?.text === text;
  }
  private isClose(): boolean {
    return this.is("<") && this.toks[this.at + 1]?.text === "/";
  }
  done(): boolean {
    return this.at >= this.toks.length;
  }

  nodes(stopAtBrace = false): Node[] {
    const out: Node[] = [];
    const stop = (): boolean => this.done() || this.isClose() || (stopAtBrace && this.is("}"));
    while (!stop()) {
      const at = this.peek()?.at ?? 0;
      if (this.is("<")) out.push(this.element());
      else if (this.is("for") && this.toks[this.at + 1]?.text === "(") out.push(this.for_loop());
      else if (this.is("{")) {
        // { Nat.show(count) }: an expression, braces counted.
        this.take("{");
        const first = this.peek();
        let expr = "";
        let depth = 0;
        while (!this.done()) {
          const t = this.take();
          if (t.text === "{") depth += 1;
          if (t.text === "}") {
            if (depth === 0) break;
            depth -= 1;
          }
          expr += t.text;
        }
        out.push({ kind: "text", parts: [{ expr, at: first?.at ?? at }], at });
      } else {
        // The raw source between the tags: tokens dropped the spaces, and
        // "Count: { n }" must keep the space before the brace.
        const start = this.peek()!.at;
        while (!this.done() && !this.is("<") && !this.is("{") && !(stopAtBrace && this.is("}"))) this.take();
        const end = this.peek()?.at ?? this.end;
        out.push({ kind: "text", parts: split_text(this.src.slice(start, end), start), at });
      }
    }
    return out;
  }

  // for (item, i) in list { <One photo={item} /> }: the body is one element,
  // because one item makes one element.
  private for_loop(): Node {
    const at = this.take().at;
    this.take("(");
    const item = this.take().text;
    this.take(",");
    const index = this.take().text;
    this.take(")");
    const into = this.take();
    if (into.text !== "in") fail(`a for reads "for (item, i) in list"`, into.at, this.src);
    const list = this.take().text;
    this.take("{");
    const body = this.nodes(true);
    this.take("}");
    if (body.length !== 1) fail(`a for body is one element, got ${body.length}`, at, this.src);
    return { kind: "for", item, index, list, body: body[0]!, at };
  }

  element(): Node {
    const open = this.take("<");
    const tag = this.take().text;
    const attrs: Attr[] = [];
    while (!this.is(">") && !this.is("/")) {
      const attr = this.take();
      if (attr.text === "on" && this.peek()?.text !== "=") {
        // on press { Msg.Next{} }: the event, then the message. It is the
        // component's `on` prop; a built-in element has no events, only an id.
        // `on={msg}` is the plain prop, and reads below like any other.
        const event = this.take();
        if (event.text !== "press") fail(`an event is "on press { Msg }"`, event.at, this.src);
        this.take("{");
        let msg = "";
        let depth = 0;
        while (!this.done()) {
          const t = this.take();
          if (t.text === "{") depth += 1;
          if (t.text === "}") {
            if (depth === 0) break;
            depth -= 1;
          }
          msg += t.text;
        }
        attrs.push({ name: "on", value: { expr: msg }, at: attr.at, end: attr.at });
        continue;
      }
      this.take("=");
      if (this.peek()?.kind === "string") {
        const value = this.take();
        attrs.push({ name: attr.text, value: value.text, at: attr.at, end: value.at + value.text.length + 2 });
      } else if (this.is("{") && attr.text === "class") {
        // class={base, danger}: names, not expressions. The compiler resolves
        // each one; there is no string lookup and no runtime table.
        this.take("{");
        const names: string[] = [];
        while (!this.is("}")) {
          const name = this.take();
          if (name.text === ",") continue;
          if (!/^[A-Za-z_][A-Za-z0-9_]*$/.test(name.text)) {
            fail(`a class is a name, got "${name.text}"`, name.at, this.src);
          }
          names.push(name.text);
        }
        const close = this.take("}");
        attrs.push({ name: "class", value: { classes: names }, at: attr.at, end: close.at + 1 });
      } else if (this.is("{") && attr.text === "style" && !(STYLE_FIELDS as readonly string[]).includes(this.peek2() ?? "")) {
        // style={ring_style(selected)}: a runtime Style, not a list of calls.
        // The compiler cannot see its fields, so it is used whole.
        this.take("{");
        const first = this.peek();
        let depth = 0;
        let close: Tok | undefined;
        while (!this.done()) {
          const t = this.take();
          if (t.text === "{") depth += 1;
          if (t.text === "}") {
            if (depth === 0) {
              close = t;
              break;
            }
            depth -= 1;
          }
        }
        if (first === undefined || close === undefined) fail(`style={…} is not closed`, attr.at, this.src);
        const expr = this.src.slice(first.at, close!.at).trim();
        attrs.push({ name: "style", value: { expr }, at: attr.at, end: close!.at + 1 });
      } else if (this.is("{") && attr.text !== "style") {
        // {0}, {Msg.Next{}}, {Nat.show(photo.id)}: the author's own expression.
        // Every attribute but `style` reads this way, `id` included: an id may
        // be computed, and the loop's index is one.
        this.take("{");
        let expr = "";
        let depth = 0;
        while (!this.done()) {
          const t = this.take();
          if (t.text === "{") depth += 1;
          if (t.text === "}") {
            if (depth === 0) break;
            depth -= 1;
          }
          expr += t.text;
        }
        // A bare number in the surface is a Nat: counts and sizes, not words.
        const typed = /^[0-9]+$/.test(expr) ? `${expr}n` : expr;
        attrs.push({ name: attr.text, value: { expr: typed }, at: attr.at, end: attr.at });
      } else if (this.is("{")) {
        this.take("{");
        const calls: StyleCall[] = [];
        while (!this.is("}")) {
          const fn = this.take();
          this.take("(");
          const args: string[] = [];
          while (!this.is(")")) {
            const t = this.take();
            if (t.text !== ",") args.push(t.text);
          }
          this.take(")");
          calls.push(style_call(fn.text, args.join(","), fn.at, this.src));
          if (this.is(",")) this.take(",");
        }
        const close = this.take("}");
        attrs.push({ name: attr.text, value: { style: calls }, at: attr.at, end: close.at + 1 });
      } else {
        fail("an attribute is a string, a style expression, or on <event> { Msg }", attr.at, this.src);
      }
    }
    if (this.is("/")) {
      this.take("/");
      this.take(">");
      return { kind: "element", tag, attrs, children: [], at: open.at };
    }
    this.take(">");
    const children: Node[] = [];
    while (!this.isClose()) children.push(...this.nodes());
    this.take("<");
    this.take("/");
    const close = this.take();
    if (close.text !== tag) fail(`<${tag}> is closed by </${close.text}>`, close.at, this.src);
    this.take(">");
    return { kind: "element", tag, attrs, children: merge_text(children), at: open.at };
  }
}

// "Hello, { name }!" is one text run, not three nodes: adjacent text merges.
const merge_text = (nodes: Node[]): Node[] => {
  const out: Node[] = [];
  for (const node of nodes) {
    const last = out[out.length - 1];
    if (node.kind === "text" && last?.kind === "text") last.parts.push(...node.parts);
    else out.push(node);
  }
  return out;
};

const split_text = (text: string, at: number): (string | { expr: string; at: number })[] => {
  const parts: (string | { expr: string; at: number })[] = [];
  let i = 0;
  while (i < text.length) {
    const open = text.indexOf("{", i);
    if (open < 0) {
      parts.push(text.slice(i));
      break;
    }
    if (open > i) parts.push(text.slice(i, open));
    const close = text.indexOf("}", open);
    if (close < 0) throw new BendxError('unclosed "{" in text');
    parts.push({ expr: text.slice(open + 1, close).trim(), at: at + open + 1 });
    i = close + 1;
  }
  return parts;
};

// A text run becomes `"a" ++ name ++ "b"`. Each piece remembers where it came
// from: the column inside the printed line and the offset in the .bendx, so a
// diagnostic about `name` lands on `name`.
// A text run becomes `"a" ++ name ++ "b"`; every piece that came from the
// surface keeps its offset, so `name` in a diagnostic is the author's `name`.
// `raw` marks a literal: its text is a quoted string and must not be read for
// `photo.id`. A piece that came from `{ ... }` is an expression and may be.
const lower_text = (node: Node): { text: string; at?: number; sep?: boolean; raw?: boolean }[] => {
  if (node.kind !== "text") throw new BendxError("a text node was expected");
  // A run is trimmed at its edges, like JSX: the indentation around a tag is
  // layout, not text. Interior spaces stay: "Hello, " before `{name}` matters.
  const parts = node.parts.slice();
  if (typeof parts[0] === "string") parts[0] = (parts[0] as string).replace(/^\s+/, "");
  const last = parts.length - 1;
  if (last >= 0 && typeof parts[last] === "string") parts[last] = (parts[last] as string).replace(/\s+$/, "");
  const out: { text: string; at?: number; sep?: boolean; raw?: boolean }[] = [];
  for (const part of parts) {
    const piece = typeof part === "string" ? JSON.stringify(part) : part.expr;
    if (piece === '""') continue;
    if (out.length > 0) out.push({ text: " ++ ", sep: true });
    out.push({ text: piece, at: typeof part === "string" ? node.at : part.at, raw: typeof part === "string" });
  }
  if (out.length === 0) out.push({ text: '""', at: node.at, raw: true });
  return out;
};

// One style call, checked where it is written: `fontSize(32)` sets the size,
// `color(#ff0000)` sets the ink. A class body and a `style={…}` expression share
// this check, so the two spellings cannot drift.
const style_call = (fn: string, raw: string, at: number, src: string): StyleCall => {
  const field = STYLE_FIELDS.find((f) => f === fn);
  if (field === undefined) {
    fail(`unknown style function "${fn}" (have: ${STYLE_FIELDS.join(", ")})`, at, src);
  }
  const args = raw.split(",").map((a) => a.trim()).filter((a) => a !== "");
  // CSS's padding shorthand: one value for every edge, then vertical/horizontal,
  // then top/horizontal/bottom, then top/right/bottom/left.
  if (fn === "pad") {
    if (args.length < 1 || args.length > 4) fail(`"pad" takes 1 to 4 edges, got ${args.length}`, at, src);
    if (!args.every((a) => /^[0-9]+$/.test(a))) fail(`"pad" takes numbers`, at, src);
    return { fn, value: { pads: args.map(Number) }, at };
  }
  if (args.length !== 1) fail(`"${fn}" takes one value`, at, src);
  const value = args[0]!;
  if (value.startsWith("#")) {
    if (STYLE_TAKEN[field] === "nat") fail(`"${fn}" needs a number`, at, src);
    if (!/^#[0-9a-fA-F]{6}$/.test(value)) fail(`"${fn}" needs #rrggbb`, at, src);
    return { fn, value: { hex: parseInt(value.slice(1), 16) }, at };
  }
  if (STYLE_TAKEN[field] === "hex") fail(`"${fn}" needs a colour`, at, src);
  if (!/^[0-9]+$/.test(value)) fail(`"${fn}" needs a number`, at, src);
  return { fn, value: { nat: Number(value) }, at };
};

// A class line is one or more calls, comma or space separated. Anything else on
// the line is a typo, not a second kind of declaration.
const CLASS_CALL = /([A-Za-z][A-Za-z0-9]*)\s*\(\s*([^)]*)\)/g;
const class_calls = (line: string, at: number, src: string): StyleCall[] => {
  const out: StyleCall[] = [];
  let rest = "";
  let last = 0;
  CLASS_CALL.lastIndex = 0;
  let m: RegExpExecArray | null;
  while ((m = CLASS_CALL.exec(line)) !== null) {
    rest += line.slice(last, m.index);
    last = m.index + m[0].length;
    out.push(style_call(m[1]!, m[2]!, at + m.index, src));
  }
  rest += line.slice(last);
  if (out.length === 0 || /[^,\s]/.test(rest)) {
    fail(`a class body is style calls like pad(8), one field each`, at, src);
  }
  return out;
};

const expand_pad = (p: number[]): [number, number, number, number] => {
  if (p.length === 1) return [p[0]!, p[0]!, p[0]!, p[0]!];
  if (p.length === 2) return [p[0]!, p[1]!, p[0]!, p[1]!];
  if (p.length === 3) return [p[0]!, p[1]!, p[2]!, p[1]!];
  return [p[0]!, p[1]!, p[2]!, p[3]!];
};

const lower_style = (calls: StyleCall[], src: string, at: number): string => {
  const values: Record<StyleField, string> = { fontSize: "0n", color: "0", pad: "Ui.Pad{0n, 0n, 0n, 0n}", gap: "0n", bg: "0" };
  for (const call of calls) {
    const field = STYLE_FIELDS.find((f) => f === call.fn);
    if (field === undefined) {
      fail(`unknown style function "${call.fn}" (have: ${STYLE_FIELDS.join(", ")})`, call.at, src);
    }
    if ("pads" in call.value) {
      if (call.fn !== "pad") fail(`"${call.fn}" takes one value`, call.at, src);
      const [top, right, bottom, left] = expand_pad(call.value.pads);
      values.pad = `Ui.Pad{${top}n, ${right}n, ${bottom}n, ${left}n}`;
    } else if ("nat" in call.value) {
      if (STYLE_TAKEN[field] === "hex") fail(`"${call.fn}" needs a colour`, call.at, src);
      values[field] = `${call.value.nat}n`;
    } else {
      if (STYLE_TAKEN[field] === "nat") fail(`"${call.fn}" needs a number`, call.at, src);
      values[field] = String(call.value.hex);
    }
  }
  return `Ui.Style{${values.fontSize}, ${values.color}, ${values.pad}, ${values.gap}, ${values.bg}}`;
};

const UI_TAGS = new Set(["Rect", "Row", "Label"]);

// One printed line per call, each carrying the source offset it came from: that
// is the whole line map, and it is enough for every diagnostic the checker
// raises — a type error lands on the element or attribute that caused it.
// A source map, not a guess: the printed text is a list of fragments, and every
// fragment that came from the surface carries the offset it came from. Mapping a
// diagnostic is then a search and an addition.
class Emit {
  readonly parts: string[] = [];
  readonly map: { gen: number; src: number }[] = [];
  private pos = 0;
  // The loop defs of the component being emitted, and the props it may read:
  // a `for` body becomes its own def, so its props are passed as parameters.
  loops = new Map<Node, string>();
  captures: string[] = [];
  // What a variable's type is, for the two places a variable exists: props and
  // a loop's item and index. `photo.id` becomes `Photo.id(photo)`, an accessor
  // the frontend prints for every declared field.
  scope = new Map<string, string>();
  constructor(
    private local: Set<string>,
    private src: string,
    private propsOf: Map<string, string>,
    // An imported component is called by its module's alias, lower-cased from
    // the file name: `import ./hello.bendx as { Hello }` binds hello.Hello.
    private aliases: Map<string, string>,
    // Every class this file can name: its own, then the ones its imports bring.
    private classes: Map<string, ClassDecl>,
  ) {}

  put(text: string, at?: number): void {
    if (at !== undefined) this.map.push({ gen: this.pos, src: at });
    this.parts.push(text);
    this.pos += text.length;
  }

  // `photo.id` is a call: Bend has no field access, and the accessor is a def.
  expr(text: string): string {
    return text.replace(/\b([a-z_][A-Za-z0-9_]*)\.([a-z_][A-Za-z0-9_]*)\b/g, (all, v: string, f: string) => {
      const type = this.scope.get(v);
      return type === undefined ? all : `${type}.${f}(${v})`;
    });
  }

  private put_piece(piece: { text: string; at?: number; raw?: boolean; sep?: boolean }): void {
    this.put(piece.raw === true || piece.sep === true ? piece.text : this.expr(piece.text), piece.sep === true ? undefined : piece.at);
  }

  newline(): void {
    this.put("\n");
  }

  // The element's one complete Style: its classes in order, then its inline
  // declarations. A class is atomic, so a later call for the same field wins.
  // A runtime Style is used whole and cannot join a class list: its fields are
  // not known here, and a runtime cascade is not this language.
  private style_of(style: Attr | undefined, classAttr: Attr | undefined, at: number): string {
    const calls: StyleCall[] = [];
    if (classAttr !== undefined) {
      if (typeof classAttr.value === "string" || !("classes" in classAttr.value)) {
        fail(`class={a, b} is a list of class names`, classAttr.at, this.src);
      }
      for (const name of classAttr.value.classes) {
        const decl = this.classes.get(name);
        if (decl === undefined) {
          const have = [...this.classes.keys()].join(", ");
          fail(`unknown class "${name}"${have === "" ? "" : ` (have: ${have})`}`, classAttr.at, this.src);
        }
        calls.push(...decl.calls);
      }
    }
    if (style !== undefined) {
      if (typeof style.value === "string") fail(`style={…} is a style expression`, style.at, this.src);
      if ("expr" in style.value) {
        if (classAttr !== undefined) {
          fail("a runtime style cannot join a class list: the compiler cannot see its fields", style.at, this.src);
        }
        return this.expr(style.value.expr);
      }
      calls.push(...style.value.style);
    }
    return calls.length === 0 ? "Ui.blank()" : lower_style(calls, this.src, at);
  }

  // A call to the generated loop def: every captured prop, then the list.
  private each(node: Node): string {
    if (node.kind !== "for") throw new BendxError("a loop was expected");
    const name = this.loops.get(node);
    if (name === undefined) fail(`for over "${node.list}" is outside a component`, node.at, this.src);
    const passed = [...this.captures, node.list, "0n", "[]"].join(", ");
    return `${name}(${passed})`;
  }

  // Children are a list of elements, unless a `for` is among them: then every
  // child is a list of its own and the lists are concatenated.
  private children(children: Node[], indent: string, inherited?: string): void {
    if (!children.some((c) => c.kind === "for")) {
      this.put(", [");
      if (children.length > 0) this.newline();
      children.forEach((child, i) => {
        this.node(child, `${indent}  `, inherited);
        if (i + 1 < children.length) this.put(",");
        this.newline();
      });
      this.put(`${indent}]`);
      return;
    }
    this.put(", ");
    // A single `for` needs no concatenation; a mix becomes `Ui.cat(a, Ui.cat(b,
    // c))`, which is the shortest thing that appends lists.
    const put_segment = (i: number): void => {
      const child = children[i]!;
      if (child.kind === "for") {
        this.put(this.each(child), child.at);
      } else {
        this.put("[", child.at);
        this.node(child, "", inherited);
        this.put("]");
      }
    };
    const fold = (i: number): void => {
      if (i + 1 === children.length) {
        put_segment(i);
        return;
      }
      this.put("Ui.cat(");
      put_segment(i);
      this.put(", ");
      fold(i + 1);
      this.put(")");
    };
    fold(0);
  }

  // An element, its attributes, and its children, each fragment mapped. A text
  // node is content of the element that holds it, so it carries that element's
  // style: `fontSize` and `color` reach the run, and a box's padding does not.
  node(node: Node, indent: string, inherited?: string): void {
    if (node.kind === "for") {
      fail("a for goes inside an element: it makes a list, not a box", node.at, this.src);
    }
    if (node.kind === "text") {
      this.put(`${indent}Ui.Label{`);
      const run = lower_text(node);
      for (const piece of run) this.put_piece(piece);
      this.put(`, ${inherited ?? "Ui.blank()"}, ""}`);
      return;
    }
    const style = node.attrs.find((a) => a.name === "style");
    const classAttr = node.attrs.find((a) => a.name === "class");
    const idAttr = node.attrs.find((a) => a.name === "id");
    // An id is a string literal or an expression: `id={Nat.show(i)}` in a loop.
    const id =
      idAttr === undefined
        ? '""'
        : typeof idAttr.value === "string"
          ? JSON.stringify(idAttr.value)
          : "expr" in idAttr.value
            ? idAttr.value.expr
            : '""';
    const props = node.attrs.filter((a) => a.name !== "style" && a.name !== "id" && a.name !== "class");
    if (node.tag === "Label") {
      // A label is content first: the text children joined, then its style.
      if (props.length > 0) fail(`<Label> takes only a style`, node.at, this.src);
      this.put(`${indent}Ui.Label{`);
      let first = true;
      for (const child of node.children) {
        if (child.kind !== "text") fail(`<Label> holds text, not elements`, child.at, this.src);
        const run = lower_text(child);
        if (first) {
          for (const piece of run) this.put_piece(piece);
          first = false;
        } else {
          this.put(" ++ ");
          for (const piece of run) this.put_piece(piece);
        }
      }
      if (first) this.put('""', node.at);
      const label_style = this.style_of(style, classAttr, node.at);
      this.put(`, ${label_style}, ${this.expr(id)}}`, node.at);
      return;
    }
    if (node.tag === "Img") {
      const value = props.find((a) => a.name === "value");
      const size = props.find((a) => a.name === "size");
      const box = props.find((a) => a.name === "box");
      if (value === undefined || size === undefined) fail(`<Img> takes value and size`, node.at, this.src);
      if (node.children.length > 0) fail(`<Img> has no children`, node.at, this.src);
      const style_source = this.style_of(style, classAttr, node.at);
      const attr = (a: Attr): string => (typeof a.value === "string" ? JSON.stringify(a.value) : "expr" in a.value ? this.expr(a.value.expr) : "");
      this.put(`Ui.Img{${style_source}, ${this.expr(id)}, `, node.at);
      this.put(attr(size!), size!.at);
      this.put(", ", node.at);
      this.put(box === undefined ? attr(size!) : attr(box), (box ?? size!).at);
      this.put(", ", node.at);
      this.put(attr(value!), value!.at);
      this.put("}", node.at);
      return;
    }
    if (UI_TAGS.has(node.tag)) {
      if (props.length > 0) fail(`<${node.tag}> takes style, class and id; an event goes to a component`, node.at, this.src);
      this.put(`${indent}Ui.${node.tag}{`);
      const style_source = this.style_of(style, classAttr, node.at);
      this.put(style_source, style?.at ?? node.at);
      this.put(`, ${this.expr(id)}`);
      if (node.children.length === 0) {
        this.put(", []}");
        return;
      }
      this.children(node.children, indent, style_source);
      this.put("}");
      return;
    }
    // A local component names its own props record; an imported one follows the
    // convention Props in its module.
    if (classAttr !== undefined) fail(`a class is for an element; a component takes a Style prop`, classAttr.at, this.src);
    if (node.children.length > 0) fail(`<${node.tag}> takes props, not children`, node.children[0]!.at, this.src);
    const isLocal = this.local.has(node.tag);
    const mod = this.aliases.get(node.tag) ?? node.tag;
    const call = isLocal ? node.tag : `${mod}.${node.tag}`;
    const propsType = isLocal ? this.propsOf.get(node.tag) ?? "Props" : `${mod}.Props`;
    this.put(`${indent}${call}(`, node.at);
    this.put(`${propsType}{`, node.at);
    props.forEach((a, i) => {
      if (i > 0) this.put(", ");
      if (typeof a.value === "string") this.put(JSON.stringify(a.value), a.at);
      else if ("expr" in a.value) this.put(this.expr(a.value.expr), a.at);
      else if ("style" in a.value) this.put(lower_style(a.value.style, this.src, a.at), a.at);
      else fail(`class={…} is for elements`, a.at, this.src);
    });
    this.put("})");
  }
}

const parse_file = (src: string): File => {
  const file: File = { imports: [], types: [], classes: [], components: [] };
  const lines = src.split("\n");
  // An import line is blanked in place, never removed: every offset below must
  // still be an offset into the file the author wrote.
  const body_lines = lines.slice();
  for (let i = 0; i < lines.length; i += 1) {
    const line = lines[i]!;
    const imp = line.match(/^\s*import\s+"?([^"\s]+)"?(?:\s+as\s+(?:\{\s*([^}]*)\}\s*|([A-Za-z_][A-Za-z0-9_]*)))?$/);
    if (imp === null) continue;
    file.imports.push({
      path: imp[1]!,
      names: imp[2] ? imp[2].split(",").map((s) => s.trim()).filter(Boolean) : null,
      alias: imp[3] ?? null,
    });
    body_lines[i] = " ".repeat(line.length);
  }
  const body = body_lines.join("\n");
  let i = 0;
  const skip = () => {
    while (true) {
      while (i < body.length && /\s/.test(body[i]!)) i += 1;
      if (!body.startsWith("//", i)) break;
      while (i < body.length && body[i] !== "\n") i += 1;
    }
  };
  while (true) {
    skip();
    if (i >= body.length) break;
    if (body.startsWith("class", i)) {
      const at = i;
      const head = body.slice(i).match(/^class\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{/);
      if (!head) fail(`a class is "class Name { fontSize(12) ... }"`, at, src);
      const decl: ClassDecl = { name: head![1]!, calls: [], at };
      const open = i + head![0].length;
      const close = body.indexOf("}", open);
      if (close < 0) fail("a class is not closed", at, src);
      const inner = body.slice(open, close);
      let line_at = open;
      for (const line of inner.split("\n")) {
        const code = line.replace(/\/\/.*$/, "");
        if (code.trim()) decl.calls.push(...class_calls(code, line_at, src));
        line_at += line.length + 1;
      }
      if (file.classes.some((c) => c.name === decl.name)) {
        fail(`class ${decl.name} is declared twice`, at, src);
      }
      file.classes.push(decl);
      i = close + 1;
      continue;
    }
    if (body.startsWith("type", i)) {
      const at = i;
      const head = body.slice(i).match(/^type\s+([A-Za-z_][A-Za-z0-9_]*)\s+is\s+Data\s*\{\s*\n/);
      if (!head) fail(`a type is "type Name is Data { field: Type }"`, at, src);
      const decl: TypeDecl = { name: head![1]!, fields: [], ctors: [], at };
      i += head![0].length;
      while (true) {
        const end = body.indexOf("\n", i);
        const line = body.slice(i, end < 0 ? body.length : end);
        if (/^\s*\}/.test(line)) {
          i = end < 0 ? body.length : end + 1;
          break;
        }
        if (line.trim()) {
          // A record field, or a bare constructor: `Next{}` makes the type an enum.
          const ctor = line.match(/^\s*([A-Z][A-Za-z0-9_]*)\s*\{\s*\}\s*$/);
          if (ctor) {
            decl.ctors.push(ctor[1]!);
          } else {
            const m = line.match(/^\s*([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([A-Za-z_][A-Za-z0-9_]*(?:<[^>]+>)?)\s*$/);
            if (!m) fail(`a field is "name: Type"`, i, src);
            decl.fields.push({ name: m![1]!, type: m![2]! });
          }
        }
        if (end < 0) fail("a type is not closed", at, src);
        i = end + 1;
      }
      file.types.push(decl);
      continue;
    }
    if (body.startsWith("def", i)) {
      const at = i;
      const head = body.slice(i).match(/^def\s+component\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)\s*\{/);
      if (!head) fail(`a component is "def component Name(props) { ... }"`, at, src);
      const name = head![1]!;
      const params = head![2]!.trim();
      const open = i + head![0].length;
      let depth = 1;
      let close = open;
      while (close < body.length && depth > 0) {
        if (body[close] === "{") depth += 1;
        else if (body[close] === "}") depth -= 1;
        close += 1;
      }
      if (depth !== 0) fail(`component ${name} is not closed`, at, src);
      const inner = body.slice(open, close - 1);
      const nodes = new Jsx(tokenize(inner, open), src, open + inner.length).nodes();
      if (nodes.length !== 1) fail(`component ${name} must have exactly one root element`, at, src);
      let props: string | null = null;
      const destructured = params.match(/^\{\s*([^}]*)\s*\}\s*:\s*([A-Za-z_][A-Za-z0-9_]*)$/);
      if (destructured) {
        const names = destructured[1]!.split(",").map((n) => n.trim()).filter(Boolean);
        const declared = file.types.find((t) => t.name === destructured[2]);
        if (!declared) fail(`component ${name} takes ${destructured[2]}, which this file does not declare`, at, src);
        const have = declared.fields.map((f) => f.name);
        if (names.length !== have.length || names.some((n, i) => n !== have[i])) {
          fail(`component ${name} destructures {${names.join(", ")}} but ${declared.name} has {${have.join(", ")}}`, at, src);
        }
        props = declared.name;
      } else if (params !== "") {
        fail(`a component takes "{}" or nothing, got "${params}"`, at, src);
      }
      file.components.push({ name, props, body: nodes[0]!, at });
      i = close;
      continue;
    }
    fail(`a declaration is "type" or "def component"`, i, src);
  }
  return file;
};

// Every `for` in a component body, in source order. One level: a loop inside a
// loop would need the outer item's type, which the surface does not know.
const collect_loops = (node: Node, out: Node[], src: string): void => {
  if (node.kind === "text") return;
  if (node.kind === "for") {
    out.push(node);
    const inner: Node[] = [];
    collect_loops(node.body, inner, src);
    if (inner.length > 0) {
      const nested = inner[0]!;
      fail("a for inside a for is not supported: build the rows in Bend", nested.at, src);
    }
    return;
  }
  for (const child of node.children) collect_loops(child, out, src);
};

// A list field is `List<&2, X>` in Bend: the element is read more than once when
// the list is walked, so the quantity is part of the type. The surface says
// `List<X>` and the frontend adds it. `Style` is the surface's name for the one
// record a runtime style is: `Ui.Style`, the type `ui.bend` declares.
const lower_type = (type: string): string => {
  if (type === "Style") return "Ui.Style";
  const m = /^List<(.+)>$/.exec(type);
  if (m === null) return type;
  return m[1]!.startsWith("&") ? type : `List<&2, ${lower_type(m[1]!)}>`;
};

// The element type of a list, `&2` or not.
const list_element = (type: string): string | null =>
  /^List<(?:&[0-9]+, )?(.+)>$/.exec(type)?.[1] ?? null;

// A class crosses a module boundary by being read, not by being imported at
// runtime: the compiler folds the declarations at the use. The cache keeps one
// read per file inside a lowering; a cycle is a build error.
const classes_of = (
  file: string,
  cache: Map<string, Map<string, ClassDecl>>,
  stack: Set<string>,
): Map<string, ClassDecl> => {
  const real = fs.realpathSync(file);
  const cached = cache.get(real);
  if (cached !== undefined) return cached;
  if (stack.has(real)) throw new BendxError("an import cycle through " + file);
  stack.add(real);
  const src = fs.readFileSync(real, "utf8");
  const parsed = parse_file(src);
  const out = new Map<string, ClassDecl>();
  for (const c of parsed.classes) out.set(c.name, c);
  for (const imp of parsed.imports) {
    if (!imp.path.endsWith(".bendx")) continue;
    const nested = classes_of(path.resolve(path.dirname(real), imp.path), cache, stack);
    for (const [name, decl] of nested) {
      if (imp.names !== null && !imp.names.includes(name)) continue;
      if (!out.has(name)) out.set(name, decl);
    }
  }
  stack.delete(real);
  cache.set(real, out);
  return out;
};

export const lower = (src: string, file?: string): Out => {
  const file_ast = parse_file(src);
  const local = new Set(file_ast.components.map((c) => c.name));
  const propsOf = new Map(file_ast.components.map((c) => [c.name, c.props ?? ""] as [string, string]));
  const aliases = new Map<string, string>();
  const alias_of = (imp: Import): string =>
    imp.alias ?? path.basename(imp.path, imp.path.endsWith(".bendx") ? ".bendx" : ".bend");
  for (const imp of file_ast.imports) {
    for (const name of imp.names ?? []) aliases.set(name, alias_of(imp));
  }
  // This file's classes first, then the ones its imports name. A class is a
  // compile-time name, so the map is all the runtime never sees.
  const classes = new Map<string, ClassDecl>();
  for (const c of file_ast.classes) classes.set(c.name, c);
  if (file !== undefined) {
    const cache = new Map<string, Map<string, ClassDecl>>();
    for (const imp of file_ast.imports) {
      if (!imp.path.endsWith(".bendx")) continue;
      const nested = classes_of(path.resolve(path.dirname(file), imp.path), cache, new Set());
      for (const [name, decl] of nested) {
        if (imp.names !== null && !imp.names.includes(name)) continue;
        if (classes.has(name)) throw new BendxError(`class ${name} is declared twice`);
        classes.set(name, decl);
      }
    }
  }
  const emit = new Emit(local, src, propsOf, aliases, classes);
  const line = (text: string, at?: number) => {
    emit.put(text, at);
    emit.newline();
  };

  // One `for` becomes one recursive def: a closure would have to capture the
  // props, and Bend's callbacks are templates with no captures, so the props
  // are parameters here and the recursion passes them along.
  const emit_loop = (loop: Node, name: string, props: TypeDecl, at: number): void => {
    if (loop.kind !== "for") return;
    const field = props.fields.find((f) => f.name === loop.list);
    if (field === undefined) {
      fail(`for iterates a props field, and ${props.name} has no "${loop.list}"`, loop.at, src);
    }
    if (props.fields.some((f) => f.name === loop.item || f.name === loop.index)) {
      fail(`the for variables ${loop.item}, ${loop.index} shadow props fields`, loop.at, src);
    }
    const element = list_element(field!.type);
    if (element === null) fail(`for iterates a List, "${loop.list}" is ${field!.type}`, loop.at, src);
    const params = [
      ...props.fields.map((f) => `+${f.name}: ${lower_type(f.type)}`),
      `+xs: ${lower_type(field!.type)}`,
      "+i: Nat",
      "acc: +List<Ui.El>",
    ];
    const again = [
      ...props.fields.map((f) => f.name),
      "rest",
      "Nat.add(i, 1n)",
      "Con{bendx_body, acc}",
    ];
    emit.scope = new Map(props.fields.map((f) => [f.name, f.type] as [string, string]));
    emit.scope.set(loop.item, element!);
    emit.scope.set(loop.index, "Nat");
    line(`def ${name}(${params.join(", ")}) -> +List<Ui.El>:`, at);
    line("  match xs:", at);
    line("    case Nil{}:", at);
    line("      List.reverse(&2, Ui.El, acc)", at);
    line(`    case Con{+${loop.item}, rest}:`, at);
    emit.put("      bendx_body : Ui.El = ", loop.at);
    emit.node(loop.body, "");
    emit.newline();
    line(`      ${name}(${again.join(", ")})`, at);
    emit.newline();
  };

  // The printed text carries its own id, because a diagnostic holds the text and
  // not the path: the marker is how a span finds its map back.
  emit.put(TAG(SEQ += 1));
  emit.newline();
  line("import Base", 0);
  line(`import ${UI_IMPORT} as Ui`, 0);
  for (const imp of file_ast.imports) {
    if (!imp.path.endsWith(".bendx") && !imp.path.endsWith(".bend")) {
      fail(`an import is a .bendx or .bend module, got ${imp.path}`, 0, src);
    }
    if (imp.names && imp.names.every((n) => (STYLE_FIELDS as readonly string[]).includes(n) || classes.has(n))) continue;
    // The import keeps .bendx: the loader lowers it in memory too, so no .bend
    // file is ever written beside the source. A .bend module is imported as is.
    // The alias is the module's own name: `import ./counter.bendx as { Counter }`
    // binds counter.Counter, and `Msg` is reached as counter.Msg.
    line(`import ${imp.path} as ${alias_of(imp)}`, 0);
  }
  emit.newline();
  for (const type of file_ast.types) {
    if (type.fields.length === 0 && type.ctors.length === 0) continue;
    line(`type ${type.name} is Data:`, type.at);
    for (const ctor of type.ctors) line(`  ${ctor}{}`, type.at);
    if (type.ctors.length === 0) {
      line(`  ${type.name}{${type.fields.map((f) => `${f.name}: ${lower_type(f.type)}`).join(", ")}}`, type.at);
    }
    emit.newline();
  }
  // A field is a def: the surface reads `photo.id`, Bend has no field access,
  // and this is the one place the two meet. Every type gets its fields as
  // accessors, so an imported .bendx module's types have them too.
  for (const type of file_ast.types) {
    for (const f of type.fields) {
      line(`def ${type.name}.${f.name}(+v: ${type.name}) -> ${lower_type(f.type)}:`, type.at);
      line(`  match v:`, type.at);
      line(`    case ${type.name}{${type.fields.map((x) => x.name).join(", ")}}:`, type.at);
      line(`      ${f.name}`, type.at);
      emit.newline();
    }
  }

  for (const c of file_ast.components) {
    const props = c.props === null ? null : file_ast.types.find((t) => t.name === c.props)!;
    const loops: Node[] = [];
    collect_loops(c.body, loops, src);
    if (loops.length > 0 && props === null) {
      fail(`component ${c.name} has a for but no props to iterate`, c.at, src);
    }
    emit.loops = new Map();
    emit.captures = props === null ? [] : props.fields.map((f) => f.name);
    loops.forEach((loop, k) => {
      const name = `${c.name}__for${k}`;
      emit.loops.set(loop, name);
      emit_loop(loop, name, props!, c.at);
    });
    emit.scope = new Map((props?.fields ?? []).map((f) => [f.name, f.type] as [string, string]));
    if (c.props) {
      line(`def ${c.name}(props: ${c.props}) -> Ui.El:`, c.at);
      line(`  match props:`, c.at);
      // `+`: a field may be read twice — `Nat.show(id)` and `Photo.name(photo)`
      // are two uses of the same value, and a field access is a function call.
      const names = props!.fields.map((f) => `+${f.name}`);
      line(`    case ${c.props}{${names.join(", ")}}:`, c.at);
      emit.node(c.body, "      ");
      emit.newline();
    } else {
      line(`def ${c.name}() -> Ui.El:`, c.at);
      emit.node(c.body, "  ");
      emit.newline();
    }
    emit.newline();
  }

  const text = emit.parts.join("");
  // Per generated line, the source line of its first mapped fragment: a
  // fallback for offsets that sit between fragments.
  const starts: number[] = [0];
  for (let i = 0; i < text.length; i += 1) if (text[i] === "\n") starts.push(i + 1);
  const lines: number[] = [];
  let mi = 0;
  for (const start of starts) {
    while (mi + 1 < emit.map.length && emit.map[mi + 1]!.gen <= start) mi += 1;
    lines.push(line_of(src, emit.map[mi]?.src ?? 0));
  }
  return { text, line: lines, map: emit.map };
};

// The types the surface does know. Everything here is declared somewhere — in
// the file, in ui.bend, or in the style table — so nothing is inferred.
const UI_SIGNATURES: Record<string, string> = {
  Rect: "Ui.Rect{style: Style, children: List<El>} : Ui.El",
  Row: "Ui.Row{style: Style, children: List<El>} : Ui.El",
  Img: "Ui.Img{style: Style, size: Nat, value: Image} : Ui.El",
  Label: "Ui.Label{content: String, style: Style} : Ui.El",
};

const STYLE_SIGNATURES: Record<StyleField, string> = {
  fontSize: "(size: Nat) -> Style",
  color: "(#rrggbb) -> Style",
  pad: "(n) | (v, h) | (t, h, b) | (t, r, b, l) -> Style",
  gap: "(n: Nat) -> Style",
  bg: "(#rrggbb) -> Style",
};

type Target = { at: number; len: number; md: string; lowering: boolean; literal?: boolean };

// Every place the editor may point at, with the span the author sees. The hover
// picks the one under the cursor; a line holding a whole element is not one.
const targets = (file: File, src: string, local: Set<string>): Target[] => {
  const out: Target[] = [];
  const walk = (node: Node): void => {
    if (node.kind === "for") {
      out.push({
        at: node.at,
        len: 3,
        md: `**for** \`for (${node.item}, ${node.index}) in ${node.list}\` — one element per item, lowered to a recursive def`,
        lowering: false,
      });
      const at_item = src.indexOf(node.item, node.at);
      if (at_item >= 0) {
        out.push({ at: at_item, len: node.item.length, md: `**${node.item}** — one item of \`${node.list}\``, lowering: false });
      }
      const at_index = src.indexOf(node.index, node.at);
      if (at_index >= 0) {
        out.push({ at: at_index, len: node.index.length, md: `**${node.index}** \`Nat\` — the position in the list`, lowering: false });
      }
      walk(node.body);
      return;
    }
    if (node.kind === "text") {
      for (const part of node.parts) {
        if (typeof part === "string") {
          // A text run is literal: "Hello" in "Hello, {name}!" is not a name.
          out.push({ at: node.at, len: Math.max(1, part.length), md: "", lowering: false, literal: true });
          continue;
        }
        out.push({ at: part.at, len: part.expr.length, md: "", lowering: false, literal: false });
        out.push({
          at: part.at,
          len: part.expr.length,
          md: `**{ ${part.expr} }** interpolation — a \`String\`; the surface has no inference, so nothing else is claimed`,
          lowering: false,
        });
      }
      return;
    }
    const signature =
      UI_SIGNATURES[node.tag] ?? `${node.tag}(${local.has(node.tag) ? "" : `${node.tag}.`}Props) -> Ui.El`;
    out.push({ at: node.at + 1, len: node.tag.length, md: `**<${node.tag}>** \`${signature}\``, lowering: true });
    for (const attr of node.attrs) {
      const type =
        typeof attr.value === "string"
          ? "String"
          : "style" in attr.value
            ? "Style"
            : "classes" in attr.value
              ? "Class list"
              : "?";
      out.push({ at: attr.at, len: attr.end - attr.at, md: `**${attr.name}** \`${attr.name}: ${type}\``, lowering: false });
      if (typeof attr.value !== "string" && "style" in attr.value) {
        for (const call of attr.value.style) {
          out.push({
            at: call.at,
            len: call.fn.length,
            md: `**${call.fn}** \`${STYLE_SIGNATURES[call.fn as StyleField] ?? "(…) -> Style"}\``,
            lowering: false,
          });
        }
      }
    }
    for (const child of node.children) walk(child);
  };
  for (const c of file.components) walk(c.body);
  for (const c of file.classes) {
    out.push({
      at: c.at + "class ".length,
      len: c.name.length,
      md: `**${c.name}** — a class: ${c.calls.map((x) => `${x.fn}(…)`).join(", ") || "empty"}`,
      lowering: false,
    });
  }
  for (const type of file.types) {
    out.push({
      at: type.at + "type ".length,
      len: type.name.length,
      md: `**${type.name}** \`${type.name}{${type.fields.map((f) => `${f.name}: ${f.type}`).join(", ")}}\` — data`,
      lowering: false,
    });
  }
  return out;
};

// The name under the cursor, as the author wrote it: `Props`, `Rect`, `name`.
const word_at = (src: string, line: number, col: number): string | null => {
  const text = src.split("\n")[line - 1];
  if (text === undefined) return null;
  const isWord = (c: string) => /[A-Za-z0-9_.]/.test(c);
  let from = Math.min(col, text.length);
  while (from > 0 && isWord(text[from - 1]!)) from -= 1;
  let to = Math.min(col, text.length);
  while (to < text.length && isWord(text[to]!)) to += 1;
  const word = text.slice(from, to);
  return word === "" ? null : word;
};

// One hover, one thing: the target under the cursor, plus the type the checker
// knows for the name under it, plus (for an element) what it lowers to.
export const hover = (
  src: string,
  line: number,
  col: number,
  lookup?: (name: string) => string | null,
): string | null => {
  let file: File;
  try {
    file = parse_file(src);
  } catch {
    return null;
  }
  const starts: number[] = [0];
  for (let i = 0; i < src.length; i += 1) if (src[i] === "\n") starts.push(i + 1);
  const at = (starts[line - 1] ?? 0) + col;

  const local = new Set(file.components.map((c) => c.name));
  const all = targets(file, src, local);
  // The innermost span wins: a style call sits inside an attribute.
  let hit: Target | null = null;
  for (const t of all) if (at >= t.at && at <= t.at + t.len) hit = t;

  const blocks: string[] = [];
  const word = word_at(src, line, col);
  if (word !== null && lookup !== undefined && hit?.literal !== true) {
    const candidates = [word, `Ui.${word}`];
    if (local.has(word)) candidates.push(`${word}.${word}`, `${word}.Props`);
    for (const candidate of candidates) {
      const typed = lookup(candidate);
      if (typed !== null) {
        blocks.push(`**${candidate}** \`${typed.replaceAll("../ui.", "Ui.").replaceAll("../", "")}\``);
        break;
      }
    }
  }
  if (hit !== null && hit.md !== "" && !blocks.some((b) => b.includes(hit!.md))) blocks.push(hit.md);
  if (hit !== null && hit.lowering) {
    const lowered = explain(src, line);
    if (lowered !== null) {
      const rows = lowered.split("\n").filter((l) => l.trim() !== "");
      const kept = rows.length > 6 ? [...rows.slice(0, 5), "```"] : rows;
      blocks.push("lowers to", kept.join("\n"));
    }
  }
  return blocks.length === 0 ? null : blocks.join("\n\n");
};

// What a line lowers to: the honest answer to "what is this?". The frontend
// knows the element, its attributes and the lowering; it does not know an
// inferred type, and does not pretend to.
export const explain = (src: string, line: number, file?: string): string | null => {
  let out: Out;
  try {
    out = lower(src, file);
  } catch {
    return null;
  }
  const printed = out.text.split("\n");
  const picked = printed.filter((_, i) => out.line[i] === line && printed[i] !== "");
  if (picked.length === 0) return null;
  return "```bend\n" + picked.join("\n") + "\n```";
};

// Where ui.bend sits, relative to the .bendx being lowered: the generated file is
// never written to disk, so the import is resolved against the source's folder.
let UI_IMPORT = process.env.BENDX_UI ?? "../ui.bend";
export const set_ui_import = (p: string): void => {
  UI_IMPORT = p;
};

// The lowering is a string, so a diagnostic carries an offset into that string.
// The first line is the marker that names the map: `# bendx:<id>`.
let SEQ = 0;
const TAG = (id: number): string => `# bendx:${id}`;
const MAPS = new Map<string, { src: string; line: number[]; map: { gen: number; src: number }[] }>();

export const register = (text: string, src: string, line: number[], map: { gen: number; src: number }[]): void => {
  const id = /^# bendx:(\d+)/.exec(text)?.[1];
  if (id !== undefined) MAPS.set(id, { src, line, map });
};

// Rewrite a span from the printed text back to the .bendx: the same line, the
// same column where the line is long enough. Then the ordinary formatter prints
// the author's line, with its own caret.
export const remap = (spn: { file: { str: string }; beg: number; end: number }, hint?: string): { beg: number; end: number; str: string } | null => {
  const id = /^# bendx:(\d+)/.exec(spn.file.str)?.[1];
  const found = id === undefined ? undefined : MAPS.get(id);
  if (found === undefined) return null;
  const { src, line, map } = found;
  const before = spn.file.str.slice(0, spn.beg).split("\n");
  const gen_line = before.length - 1;
  const src_line = (line[gen_line] ?? 1) - 1;
  const col = before[before.length - 1]!.length;
  const starts: number[] = [0];
  for (let i = 0; i < src.length; i += 1) if (src[i] === "\n") starts.push(i + 1);
  let beg = Math.min((starts[src_line] ?? 0) + col, src.length);
  // The fragment is exact: its offset in the .bendx plus the distance the
  // diagnostic sits into it.
  let lo = 0;
  let hi = map.length - 1;
  let best: { gen: number; src: number } | null = null;
  while (lo <= hi) {
    const mid = (lo + hi) >> 1;
    if (map[mid]!.gen <= spn.beg) {
      best = map[mid]!;
      lo = mid + 1;
    } else hi = mid - 1;
  }
  if (best !== null) beg = Math.min(best.src + (spn.beg - best.gen), src.length);
  // The checker names a term, not a token: `a defined name` points at the whole
  // element. The term it names is the token the author wants to see, so when the
  // name is on that line, the caret goes there.
  if (hint !== undefined && hint !== "") {
    const lineBeg = starts[src_line] ?? 0;
    const nl = src.indexOf("\n", lineBeg);
    const lineEnd = nl < 0 ? src.length : nl;
    const at = src.slice(lineBeg, lineEnd).indexOf(hint);
    if (at >= 0) beg = lineBeg + at;
  }
  const end = Math.min(beg + 1, src.length);
  return { beg, end, str: src };
};

// bun bend2/bendx.ts --explain <file.bendx> <line>
if (import.meta.main) {
  const args = process.argv.slice(2);
  if (args[0] === "--explain") {
    const src = fs.readFileSync(args[1]!, "utf8");
    const out = explain(src, Number(args[2]));
    if (out === null) process.exit(1);
    process.stdout.write(out + "\n");
    process.exit(0);
  }
  console.error("usage: bun bend2/bendx.ts --explain <file.bendx> <line>");
  process.exit(2);
}
