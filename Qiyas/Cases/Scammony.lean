import Qiyas.Dialogue

namespace Qiyas.Scammony

inductive Mas where
  | riba

inductive Root where
  | wood
  | food

inductive Branch where
  | scammony

inductive Ruling where
  | permitted
  | forbidden
  deriving DecidableEq

inductive Attribute where
  | nonNourishing
  | ingested

def ruling : Mas → Root → Ruling
  | .riba, .wood => .permitted
  | .riba, .food => .forbidden

def sharedAttribute : Root → Attribute
  | .wood => .nonNourishing
  | .food => .ingested

def rulingsOf : Attribute → Nat
  | .nonNourishing => 1
  | .ingested      => 2

def score (_ : Context Mas Branch) (a : Root) : Nat :=
  rulingsOf (sharedAttribute a)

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

theorem wood_lt_food :
    lt t ⟨.scammony, .riba⟩ .wood .food := by
  simp [lt, t, score, sharedAttribute, rulingsOf]

theorem food_preferred :
    PreferredRootFor s t ⟨.scammony, .riba⟩ .food := by
  have hTop : ∀ b, Admissible s ⟨.scammony, .riba⟩ b → t ⟨.scammony, .riba⟩ b .food := by
    intro b _
    cases b <;> simp [t, score, sharedAttribute, rulingsOf]
  exact preferred_of_top admissible hTop

theorem scammony_riba_forbidden :
    Zann s t ⟨.scammony, .riba⟩ .forbidden := by
  exact zann_of_preferred food_preferred

theorem scammony_riba_not_permitted :
    ¬ Zann s t ⟨.scammony, .riba⟩ .permitted := by
  apply not_zann_of
  intro a hp
  cases a with
  | food => simp [ruling]
  | wood =>
    obtain ⟨-, hMax⟩ := hp
    exact absurd wood_lt_food (hMax .food admissible)

/-! ## Dialogue, pp. 31–33 -/

def rootText : Root → String
  | .wood => "wood"
  | .food => "food"

def rulingText : Ruling → String
  | .permitted => "ribā does not apply"
  | .forbidden => "ribā applies"

def factsText : Root → List String
  | .wood => ["does not nourish"]
  | .food => ["is ingested"]

def ribaDialogue : CaseDialogue s t ⟨.scammony, .riba⟩ where
  id            := "scammony.riba"
  question      := "Does ribā apply to scammony?"
  ruling        := .forbidden
  justification := Justification.ofPreferred (a := Root.food) food_preferred
  cite          := (citation% food_preferred)
  blocked       := [Blocked.ofRival (citation% wood_lt_food) admissible wood_lt_food]
  facts         := factsText

def records : List Record :=
  [ ribaDialogue.toRecord "scammony" rootText rulingText ]

end Qiyas.Scammony
