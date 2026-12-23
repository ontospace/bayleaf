import { go } from "@codemirror/lang-go"
import { java } from "@codemirror/lang-java"
import { javascript } from "@codemirror/lang-javascript"
import { python } from "@codemirror/lang-python"
import { rust } from "@codemirror/lang-rust"
import { StreamLanguage } from "@codemirror/language"
import type { Extension } from "@codemirror/state"
import type { CodegenTarget } from "../types"

const boogieLang = StreamLanguage.define({
  startState: () => ({}),
  token(stream) {
    if (stream.eatSpace()) return null
    if (stream.match("//")) {
      stream.skipToEnd()
      return "lineComment"
    }
    if (stream.match(/"[^"]*"/)) return "string"
    if (stream.match(/\d+/)) return "number"
    if (stream.match(/[A-Za-z_#$][A-Za-z0-9_#$.']*/)) {
      const w = stream.current()
      if (
        /^(type|const|var|function|procedure|implementation|axiom|requires|ensures|modifies|returns|assume|assert|havoc|call|goto|if|else|return|forall|exists|old|true|false|unique)$/.test(
          w
        )
      ) {
        return "keyword"
      }
      if (/^(int|bool|real)$/.test(w)) return "typeName"
      return "variableName"
    }
    stream.next()
    return null
  },
})

const smt2Lang = StreamLanguage.define({
  startState: () => ({}),
  token(stream) {
    if (stream.eatSpace()) return null
    if (stream.match(";")) {
      stream.skipToEnd()
      return "lineComment"
    }
    if (stream.match(/"(?:\\.|[^"\\])*"/)) return "string"
    if (stream.match(/\|[^|]*\|/)) return "variableName"
    if (stream.match(/:[A-Za-z0-9_-]+/)) return "meta"
    if (stream.match(/\d+/)) return "number"
    if (stream.match(/[()]/)) return "bracket"
    if (stream.match(/[A-Za-z_!$%&*+\-./:<=>?@^~][A-Za-z0-9_!$%&*+\-./:<=>?@^~]*/)) {
      const w = stream.current()
      if (
        /^(set-option|set-logic|set-info|declare-sort|declare-const|declare-fun|define-fun|declare-datatypes|assert|push|pop|check-sat|get-value|get-model|get-info|forall|exists|let|and|or|not|ite|distinct|true|false)$/.test(
          w
        )
      ) {
        return "keyword"
      }
      if (/^(Int|Bool|Real|String)$/.test(w)) return "typeName"
      return "variableName"
    }
    stream.next()
    return null
  },
})

export function languageForTarget(target: CodegenTarget): Extension {
  switch (target) {
    case "rs":
      return rust()
    case "js":
      return javascript()
    case "py":
      return python()
    case "go":
      return go()
    case "cs":
    case "java":
      return java()
  }
}

export function languageForBoogie(): Extension {
  return boogieLang
}

export function languageForSmt2(): Extension {
  return smt2Lang
}

export function languageForJson(): Extension {
  return javascript({ jsx: false, typescript: false })
}
