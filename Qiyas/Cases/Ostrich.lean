import Qiyas.Dialogue

/-! Ostrich, type II.2 (proximity): the penalty for killing an ostrich in iḥrām. Q 5:95; al-Zarkashī 7:58; Young §32. The shared properties are ours. -/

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

/-- The ruling of each root -/
def ruling : Mas → Root → Ruling
  | .penalty, .camel => .sacrificeCamel
  | .penalty, .cow   => .sacrificeCow

/-- The properties that the ostrich shares with each root (our data) -/
def shared : Branch → Root → List Property
  | .ostrich, .camel => [.longNeck, .longLegs, .large]
  | .ostrich, .cow   => [.large]

/-- Weight = the number of shared properties -/
def score (c : Context Mas Branch) (a : Root) : Nat :=
  (shared c.far a).length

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

/-- The camel outweighs the cow strictly -/
theorem cow_lt_camel :
    lt t ⟨.ostrich, .penalty⟩ .cow .camel := by
  simp [lt, t, score, shared]

/-- The camel is preferred -/
theorem camel_preferred :
    PreferredRootFor s t ⟨.ostrich, .penalty⟩ .camel := by
  have hTop : ∀ b, Admissible s ⟨.ostrich, .penalty⟩ b → t ⟨.ostrich, .penalty⟩ b .camel := by
    intro b _
    cases b <;> simp [t, score, shared]
  exact preferred_of_top admissible hTop

/-- "Sacrifice a camel" is ẓannī for the ostrich -/
theorem ostrich_penalty_camel :
    Zann s t ⟨.ostrich, .penalty⟩ .sacrificeCamel := by
  exact zann_of_preferred camel_preferred

/-- "Sacrifice a cow" is not ẓannī for the ostrich -/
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
