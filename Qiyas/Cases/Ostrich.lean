import Qiyas.Dialogue

namespace Qiyas.Ostrich

inductive Mas where
  | penalty

inductive Root where
  | camel
  | cow

inductive Branch where
  | ostrich

inductive Ruling where
  | sacrificeCamel
  | sacrificeCow
  deriving DecidableEq

inductive Property where
  | longNeck
  | longLegs
  | large

def ruling : Mas → Root → Ruling
  | .penalty, .camel => .sacrificeCamel
  | .penalty, .cow   => .sacrificeCow

def shared : Branch → Root → List Property
  | .ostrich, .camel => [.longNeck, .longLegs, .large]
  | .ostrich, .cow   => [.large]

def score (c : Context Mas Branch) (a : Root) : Nat :=
  (shared c.far a).length

def similar (_ : Context Mas Branch) (_ : Root) : Prop :=
  True

def naqd (_ : Context Mas Branch) (_ : Root) : Prop :=
  False

def s : Shabah Mas Root Branch Ruling where
  ruling  := ruling
  Similar := similar
  Naqd    := naqd

@[simp] theorem s_ruling (m : Mas) (a : Root) : s.ruling m a = ruling m a := rfl
@[simp] theorem s_similar (c : Context Mas Branch) (a : Root) : s.Similar c a = similar c a := rfl
@[simp] theorem s_naqd (c : Context Mas Branch) (a : Root) : s.Naqd c a = naqd c a := rfl

def t : Tarjih Mas Root Branch :=
  fun c a b => score c a ≤ score c b

theorem admissible {c : Context Mas Branch} {a : Root} : Admissible s c a := by
  refine ⟨?_, ?_⟩ <;> simp [similar, naqd]

theorem cow_lt_camel :
    lt t ⟨.ostrich, .penalty⟩ .cow .camel := by
  simp [lt, t, score, shared]

theorem camel_preferred :
    PreferredRootFor s t ⟨.ostrich, .penalty⟩ .camel := by
  have hTop : ∀ b, Admissible s ⟨.ostrich, .penalty⟩ b → t ⟨.ostrich, .penalty⟩ b .camel := by
    intro b _
    cases b <;> simp [t, score, shared]
  exact preferred_of_top admissible hTop

theorem ostrich_penalty_camel :
    Zann s t ⟨.ostrich, .penalty⟩ .sacrificeCamel := by
  exact zann_of_preferred camel_preferred

theorem ostrich_penalty_not_cow :
    ¬ Zann s t ⟨.ostrich, .penalty⟩ .sacrificeCow := by
  apply not_zann_of
  intro a hp
  cases a with
  | camel => simp [ruling]
  | cow =>
    obtain ⟨-, hMax⟩ := hp
    exact absurd cow_lt_camel (hMax .camel admissible)

/-! ## Dialogue (not in the paper) -/

def rootText : Root → String
  | .camel => "camel"
  | .cow   => "cow"

def rulingText : Ruling → String
  | .sacrificeCamel => "sacrifice a camel"
  | .sacrificeCow   => "sacrifice a cow"

def propertyText : Property → String
  | .longNeck => "has a long neck"
  | .longLegs => "has long legs"
  | .large    => "is large"

def penaltyDialogue : CaseDialogue s t ⟨.ostrich, .penalty⟩ where
  id            := "ostrich.penalty"
  question      := "What is the penalty for killing an ostrich during iḥrām?"
  ruling        := .sacrificeCamel
  justification := Justification.ofPreferred (a := Root.camel) camel_preferred
  cite          := (citation% camel_preferred)
  blocked       := [Blocked.ofRival (citation% cow_lt_camel) admissible cow_lt_camel]
  facts         := fun a => (shared .ostrich a).map propertyText

def records : List Record :=
  [ penaltyDialogue.toRecord "ostrich" rootText rulingText ]

end Qiyas.Ostrich
