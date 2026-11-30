import Lean
import Qiyas.Claims

/-!
The dialogue layer.

* `Justification`: the paper's package (x, r, h), §3. Its fields answer the
  three challenges of §3: the witness, the ranking and the transfer.
* `Blocked`: the Respondent's attack on a root. The kind of reason is fixed by
  the proof that builds the value.
* `CaseDialogue`: one context of one case, with its justification and its attacks.
* `Record`: the same content as plain data, for the interface.

Each `Record` comes from a value that carries a proof. The texts in words
(questions and facts) are written by hand and are not checked by Lean.
-/

namespace Qiyas

/-! ## Citations

`citation% foo` checks that the theorem `foo` exists, and copies its statement
into a string at compile time. So the name and the text always agree. -/

/-- A theorem name with its statement as text -/
structure Citation where
  name      : Lean.Name
  statement : String

open Lean Elab Term Meta in
/-- `citation% thm` = the name and the statement of `thm`, copied at compile time -/
elab "citation% " id:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo id
  let info ← getConstInfo name
  let text := (← ppExpr info.type).pretty 10000
  return mkApp2 (mkConst ``Citation.mk) (toExpr name) (mkStrLit text)

variable {Mas Asl Far Hukm : Type}

/-! ## The Proponent's package -/

/-- The Proponent's package (§3): a root, why it is admissible, why no rival wins, and its ruling -/
structure Justification (S : Shabah Mas Asl Far Hukm) (le : Tarjih Mas Asl Far)
    (c : Context Mas Far) (h : Hukm) where
  root     : Asl
  howSo    : Admissible S c root
  noRival  : ∀ b, Admissible S c b → ¬ lt le c root b
  transfer : S.ruling c.mas root = h

variable {S : Shabah Mas Asl Far Hukm} {le : Tarjih Mas Asl Far}
  {c : Context Mas Far} {h : Hukm} {a b : Asl}

namespace Justification

/-- The root of a justification is preferred -/
theorem preferred (j : Justification S le c h) :
    PreferredRootFor S le c j.root :=
  ⟨j.howSo, j.noRival⟩

/-- Each justification is a reason for a ẓann. -/
theorem zann (j : Justification S le c h) : Zann S le c h :=
  ⟨j.root, j.preferred, j.transfer⟩

/-- A preferred root gives a justification for its own ruling. -/
def ofPreferred (hp : PreferredRootFor S le c a) :
    Justification S le c (S.ruling c.mas a) where
  root     := a
  howSo    := And.left hp
  noRival  := And.right hp
  transfer := rfl

/-- The root of a justification has no naqḍ -/
theorem noNaqd (j : Justification S le c h) : ¬ S.Naqd c j.root := by
  intro hNaqd
  obtain ⟨-, hNoNaqd⟩ := j.howSo
  exact hNoNaqd hNaqd

end Justification

/-! ## The Respondent's attacks -/

/-- No justification can use a root that is not admissible. -/
theorem inadmissible_blocks (hNot : ¬ Admissible S c a) (j : Justification S le c h) :
    j.root ≠ a := by
  intro hRoot
  apply hNot
  rw [← hRoot]
  exact j.howSo

/-- No justification can use a root with a naqḍ. -/
theorem naqd_blocks (hNaqd : S.Naqd c a) (j : Justification S le c h) :
    j.root ≠ a := by
  intro hRoot
  apply j.noNaqd
  rw [hRoot]
  exact hNaqd

/-- No justification can use a root when an admissible rival is strictly better. -/
theorem rival_blocks (hbAdm : Admissible S c b) (hlt : lt le c a b)
    (j : Justification S le c h) :
    j.root ≠ a := by
  intro hRoot
  apply j.noRival b hbAdm
  rw [hRoot]
  exact hlt

/-- The three kinds of reason for which a root loses. -/
inductive Reason (Asl : Type) where
  | inadmissible
  | naqd
  | rival (winner : Asl)

/-- A blocked root; its constructors set the reason from the proof, so the two always agree -/
structure Blocked (S : Shabah Mas Asl Far Hukm) (le : Tarjih Mas Asl Far)
    (c : Context Mas Far) where
  root   : Asl
  reason : Reason Asl
  cite   : Citation
  blocks : ∀ (r : Hukm) (j : Justification S le c r), j.root ≠ root

/-- Block a root that is not admissible -/
def Blocked.ofInadmissible (cite : Citation) (hNot : ¬ Admissible S c a) :
    Blocked S le c where
  root   := a
  reason := .inadmissible
  cite   := cite
  blocks := fun _ j => inadmissible_blocks hNot j

/-- Block a root that has a naqḍ -/
def Blocked.ofNaqd (cite : Citation) (hNaqd : S.Naqd c a) :
    Blocked S le c where
  root   := a
  reason := .naqd
  cite   := cite
  blocks := fun _ j => naqd_blocks hNaqd j

/-- Block a root that an admissible rival outweighs strictly -/
def Blocked.ofRival (cite : Citation) (hbAdm : Admissible S c b) (hlt : lt le c a b) :
    Blocked S le c where
  root   := a
  reason := .rival b
  cite   := cite
  blocks := fun _ j => rival_blocks hbAdm hlt j

/-! ## One context of one case -/

/-- One question of one case: the justified ruling and the blocked roots -/
structure CaseDialogue (S : Shabah Mas Asl Far Hukm) (le : Tarjih Mas Asl Far)
    (c : Context Mas Far) where
  id            : String
  question      : String
  ruling        : Hukm
  justification : Justification S le c ruling
  cite          : Citation
  blocked       : List (Blocked S le c)
  facts         : Asl → List String

/-! ## Plain records for the interface -/

/-- A citation as plain text, for JSON -/
structure CiteRecord where
  name      : String
  statement : String

/-- Convert a citation to plain text -/
def Citation.toRecord (x : Citation) : CiteRecord where
  name      := x.name.toString
  statement := x.statement

/-- A blocked root as plain data, for JSON -/
structure BlockRecord where
  root      : String
  reason    : String
  rival     : Option String
  facts     : List String
  cite      : CiteRecord
  principle : CiteRecord

/-- A case dialogue as plain data, for JSON -/
structure Record where
  caseName  : String
  id        : String
  question  : String
  ruling    : String
  root      : String
  facts     : List String
  cite      : CiteRecord
  principle : CiteRecord
  blocked   : List BlockRecord

/-- The reason as one word -/
def Reason.text : Reason Asl → String
  | .inadmissible => "inadmissible"
  | .naqd         => "naqd"
  | .rival _      => "rival"

/-- The general theorem behind each reason -/
def Reason.principle : Reason Asl → Citation
  | .inadmissible => citation% inadmissible_blocks
  | .naqd         => citation% naqd_dominance
  | .rival _      => citation% rival_blocks

/-- The winning rival, if the reason is a rival -/
def Reason.winner : Reason Asl → Option Asl
  | .rival w => some w
  | _        => none

/-- Convert a blocked root to plain data -/
def Blocked.toRecord (rootText : Asl → String) (facts : Asl → List String)
    (x : Blocked S le c) : BlockRecord where
  root      := rootText x.root
  reason    := x.reason.text
  rival     := x.reason.winner.map rootText
  facts     := facts x.root
  cite      := x.cite.toRecord
  principle := x.reason.principle.toRecord

/-- Convert a case dialogue to plain data -/
def CaseDialogue.toRecord (d : CaseDialogue S le c) (caseName : String)
    (rootText : Asl → String) (rulingText : Hukm → String) : Record where
  caseName  := caseName
  id        := d.id
  question  := d.question
  ruling    := rulingText d.ruling
  root      := rootText d.justification.root
  facts     := d.facts d.justification.root
  cite      := d.cite.toRecord
  principle := (citation% zann_of_preferred).toRecord
  blocked   := d.blocked.map (Blocked.toRecord rootText d.facts)

end Qiyas
