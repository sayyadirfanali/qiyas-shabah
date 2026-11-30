import Qiyas.Dialogue

/-! Ṭahāra, type II.3 (genus). al-Zarkashī 7:58; Young §§35–36. The roots and the branch are abstract: the names are ours. -/

namespace Qiyas.Tahara

inductive Mas where
  | question

inductive Genus where
  | tahara
  | salat
  deriving DecidableEq

inductive Root where
  | taharaRoot
  | salatRoot

inductive Branch where
  | taharaBranch

inductive Ruling where
  | taharaRuling
  | salatRuling
  deriving DecidableEq

/-- The ruling of each root -/
def ruling : Mas → Root → Ruling
  | .question, .taharaRoot => .taharaRuling
  | .question, .salatRoot  => .salatRuling

/-- The genus of each root -/
def rootGenus : Root → Genus
  | .taharaRoot => .tahara
  | .salatRoot  => .salat

/-- The genus of the branch -/
def branchGenus : Branch → Genus
  | .taharaBranch => .tahara

/-- Weight = 1 for the same genus as the branch, otherwise 0 -/
def score (c : Context Mas Branch) (a : Root) : Nat :=
  if rootGenus a = branchGenus c.far then 1 else 0

/-- Every root is similar -/
def similar (_ : Context Mas Branch) (_ : Root) : Prop :=
  True

/-- No naqḍ in this case -/
def naqd (_ : Context Mas Branch) (_ : Root) : Prop :=
  False

def s : Shabah Mas Root Branch Ruling where
  ruling  := ruling
  Similar := similar
  Naqd    := naqd

@[simp] theorem s_ruling (m : Mas) (a : Root) : s.ruling m a = ruling m a := rfl
@[simp] theorem s_similar (c : Context Mas Branch) (a : Root) : s.Similar c a = similar c a := rfl
@[simp] theorem s_naqd (c : Context Mas Branch) (a : Root) : s.Naqd c a = naqd c a := rfl

/-- Weigh by the score -/
def t : Tarjih Mas Root Branch :=
  fun c a b => score c a ≤ score c b

/-- Every root is admissible -/
theorem admissible {c : Context Mas Branch} {a : Root} : Admissible s c a := by
  refine ⟨?_, ?_⟩ <;> simp [similar, naqd]

/-- The root of the same genus outweighs the other root strictly -/
theorem salatRoot_lt_taharaRoot :
    lt t ⟨.taharaBranch, .question⟩ .salatRoot .taharaRoot := by
  simp [lt, t, score, rootGenus, branchGenus]

/-- The root of the same genus is preferred -/
theorem taharaRoot_preferred :
    PreferredRootFor s t ⟨.taharaBranch, .question⟩ .taharaRoot := by
  have hTop : ∀ b, Admissible s ⟨.taharaBranch, .question⟩ b →
      t ⟨.taharaBranch, .question⟩ b .taharaRoot := by
    intro b _
    cases b <;> simp [t, score, rootGenus, branchGenus]
  exact preferred_of_top admissible hTop

/-- The ruling of the same genus is ẓannī -/
theorem same_genus_wins :
    Zann s t ⟨.taharaBranch, .question⟩ .taharaRuling := by
  exact zann_of_preferred taharaRoot_preferred

/-- The ruling of the other genus is not ẓannī -/
theorem other_genus_loses :
    ¬ Zann s t ⟨.taharaBranch, .question⟩ .salatRuling := by
  apply not_zann_of
  intro a hp
  cases a with
  | taharaRoot => simp [ruling]
  | salatRoot =>
    obtain ⟨-, hMax⟩ := hp
    exact absurd salatRoot_lt_taharaRoot (hMax .taharaRoot admissible)

/-! ## Dialogue (not in the paper) -/

def rootText : Root → String
  | .taharaRoot => "root of ṭahāra"
  | .salatRoot  => "root of ṣalāt"

def rulingText : Ruling → String
  | .taharaRuling => "the ruling of the ṭahāra root"
  | .salatRuling  => "the ruling of the ṣalāt root"

def factsText : Root → List String
  | .taharaRoot => ["is of the same genus (ṭahāra)"]
  | .salatRoot  => ["is of another genus (ṣalāt)"]

def genusDialogue : CaseDialogue s t ⟨.taharaBranch, .question⟩ where
  id            := "tahara.genus"
  question      := "Which root does a branch case of ṭahāra follow?"
  ruling        := .taharaRuling
  justification := Justification.ofPreferred (a := Root.taharaRoot) taharaRoot_preferred
  cite          := (citation% taharaRoot_preferred)
  blocked       :=
    [Blocked.ofRival (citation% salatRoot_lt_taharaRoot) admissible salatRoot_lt_taharaRoot]
  facts         := factsText

def records : List Record :=
  [ genusDialogue.toRecord "tahara" rootText rulingText ]

end Qiyas.Tahara
