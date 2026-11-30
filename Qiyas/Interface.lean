import Lean.Data.Json
import Qiyas.Cases.Slave
import Qiyas.Cases.Witness
import Qiyas.Cases.Scammony
import Qiyas.Cases.Rosewater
import Qiyas.Cases.Colour
import Qiyas.Cases.Ostrich
import Qiyas.Cases.Tahara
import Qiyas.Cases.Bile

/-!
The interface: a question as JSON in, an answer as JSON out.

A question has three fields:
* `id`: the context, for example `"slave.ownership"`;
* `challenge`: one of `"whichRoot"`, `"howSo"`, `"whyRuling"`, `"whyNot"`, `"claim"`;
* `root`: a root name for `"whyNot"` and `"claim"`, otherwise `null`.

Each answer is read from a `Record`, and each `Record` comes from a checked
`CaseDialogue`.
-/

namespace Qiyas

open Lean

deriving instance ToJson, FromJson for CiteRecord
deriving instance ToJson, FromJson for BlockRecord
deriving instance ToJson, FromJson for Record

/-- The records of all cases -/
def allRecords : List Record :=
  Slave.records ++ Witness.records ++ Scammony.records ++ Rosewater.records ++
  Colour.records ++ Ostrich.records ++ Tahara.records ++ Bile.records

/-- A question from the front end -/
structure Query where
  id        : String
  challenge : String
  root      : Option String
  deriving ToJson, FromJson

/-- An answer to the front end -/
structure Response where
  status    : String
  id        : String
  challenge : String
  root      : Option String := none
  ruling    : Option String := none
  facts     : List String := []
  reason    : Option String := none
  rival     : Option String := none
  cite      : List CiteRecord := []
  message   : Option String := none
  deriving ToJson, FromJson

/-- An answer that reports an error -/
def failure (q : Query) (msg : String) : Response :=
  { status := "error", id := q.id, challenge := q.challenge, message := some msg }

/-- The answer for a root that the Proponent defends. -/
def acceptRoot (q : Query) (r : Record) : Response :=
  { status := "accepted", id := q.id, challenge := q.challenge,
    root := some r.root, ruling := some r.ruling, facts := r.facts,
    cite := [r.cite, r.principle] }

/-- The answer for a root that the Respondent blocks. -/
def blockRoot (q : Query) (b : BlockRecord) : Response :=
  { status := "blocked", id := q.id, challenge := q.challenge,
    root := some b.root, facts := b.facts, reason := some b.reason, rival := b.rival,
    cite := [b.cite, b.principle] }

/-- The answer about a named root: accepted, blocked, or unknown -/
def answerAbout (q : Query) (r : Record) (name : String) : Response :=
  if name == r.root then
    acceptRoot q r
  else
    match r.blocked.find? (fun b => b.root == name) with
    | some b => blockRoot q b
    | none   => failure q s!"unknown root: {name}"

/-- Find the record for the question and answer the challenge -/
def respondTo (q : Query) : Response :=
  match allRecords.find? (fun r => r.id == q.id) with
  | none => failure q s!"unknown id: {q.id}"
  | some r =>
    match q.challenge with
    | "whichRoot" =>
      { status := "ok", id := q.id, challenge := q.challenge,
        root := some r.root, ruling := some r.ruling, cite := [r.cite] }
    | "howSo" =>
      { status := "ok", id := q.id, challenge := q.challenge,
        root := some r.root, facts := r.facts, cite := [r.cite] }
    | "whyRuling" =>
      { status := "ok", id := q.id, challenge := q.challenge,
        root := some r.root, ruling := some r.ruling, cite := [r.cite, r.principle] }
    | "whyNot" | "claim" =>
      match q.root with
      | some name => answerAbout q r name
      | none      => failure q "this challenge needs a root"
    | other => failure q s!"unknown challenge: {other}"

end Qiyas
