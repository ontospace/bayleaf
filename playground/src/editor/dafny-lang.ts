import { StreamLanguage } from "@codemirror/language"

const KEYWORDS = new Set([
  "abstract",
  "allocated",
  "as",
  "assert",
  "assigned",
  "assume",
  "break",
  "by",
  "calc",
  "case",
  "class",
  "codatatype",
  "const",
  "constructor",
  "continue",
  "datatype",
  "decreases",
  "downto",
  "else",
  "ensures",
  "exists",
  "expect",
  "export",
  "extends",
  "forall",
  "fresh",
  "function",
  "ghost",
  "greatest",
  "hide",
  "if",
  "import",
  "in",
  "include",
  "invariant",
  "is",
  "iterator",
  "label",
  "least",
  "lemma",
  "match",
  "method",
  "modifies",
  "modify",
  "module",
  "nameonly",
  "new",
  "newtype",
  "old",
  "older",
  "opaque",
  "opened",
  "predicate",
  "print",
  "provides",
  "reads",
  "refines",
  "return",
  "returns",
  "reveal",
  "reveals",
  "static",
  "then",
  "this",
  "to",
  "trait",
  "twostate",
  "type",
  "unchanged",
  "var",
  "while",
  "witness",
  "yield",
  "yields",
])

const ATOMS = new Set(["true", "false", "null"])

const TYPES = new Set([
  "array",
  "array2",
  "array3",
  "bool",
  "bv1",
  "bv8",
  "bv16",
  "bv32",
  "bv64",
  "bv128",
  "char",
  "imap",
  "int",
  "iset",
  "map",
  "multiset",
  "nat",
  "object",
  "ORDINAL",
  "real",
  "seq",
  "set",
  "string",
])

type DafnyState = {
  commentDepth: number
  inVerbatim: boolean
}

export const dafnyLanguage = StreamLanguage.define<DafnyState>({
  name: "dafny",
  startState: () => ({ commentDepth: 0, inVerbatim: false }),
  token(stream, state) {
    if (state.commentDepth > 0) {
      while (!stream.eol()) {
        if (stream.match("/*")) {
          state.commentDepth += 1
        } else if (stream.match("*/")) {
          state.commentDepth -= 1
          if (state.commentDepth === 0) break
        } else {
          stream.next()
        }
      }
      return "blockComment"
    }

    if (state.inVerbatim) {
      while (!stream.eol()) {
        if (stream.match('""')) {
          continue
        }
        if (stream.next() === '"') {
          state.inVerbatim = false
          break
        }
      }
      return "string"
    }

    if (stream.eatSpace()) return null

    if (stream.match("//")) {
      stream.skipToEnd()
      return "lineComment"
    }

    if (stream.match("/*")) {
      state.commentDepth = 1
      while (!stream.eol()) {
        if (stream.match("/*")) {
          state.commentDepth += 1
        } else if (stream.match("*/")) {
          state.commentDepth -= 1
          if (state.commentDepth === 0) break
        } else {
          stream.next()
        }
      }
      return "blockComment"
    }

    if (stream.match('@"')) {
      state.inVerbatim = true
      while (!stream.eol()) {
        if (stream.match('""')) continue
        if (stream.next() === '"') {
          state.inVerbatim = false
          break
        }
      }
      return "string"
    }

    if (stream.peek() === '"') {
      stream.next()
      let escaped = false
      while (!stream.eol()) {
        const ch = stream.next()
        if (escaped) {
          escaped = false
        } else if (ch === "\\") {
          escaped = true
        } else if (ch === '"') {
          break
        }
      }
      return "string"
    }

    if (stream.peek() === "'") {
      stream.next()
      if (stream.peek() === "\\") {
        stream.next()
        stream.next()
      } else {
        stream.next()
      }
      if (stream.peek() === "'") stream.next()
      return "string"
    }

    if (stream.match("{:")) {
      return "meta"
    }

    if (stream.match(/0x[0-9a-fA-F_]+/) || stream.match(/\d[\d_]*(\.\d[\d_]*)?/)) {
      return "number"
    }

    if (stream.match(/<==>|==>|<==|:=|\.\.|!=|<=|>=|&&|\|\||!!|\+|\-|\*|\/|%|<|>|=|!|\|/)) {
      return "operator"
    }

    if (stream.match(/[A-Za-z_][A-Za-z0-9_']*/)) {
      const word = stream.current()
      if (KEYWORDS.has(word)) return "keyword"
      if (ATOMS.has(word)) return "atom"
      if (TYPES.has(word) || /^bv\d+$/.test(word) || /^array\d+$/.test(word)) return "typeName"
      if (/^[A-Z]/.test(word)) return "className"
      return "variableName"
    }

    stream.next()
    return null
  },
  languageData: {
    commentTokens: { line: "//", block: { open: "/*", close: "*/" } },
    closeBrackets: { brackets: ["(", "[", "{", '"'] },
  },
})
