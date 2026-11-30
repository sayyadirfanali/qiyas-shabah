import Qiyas.Dialogue

/-!
Honey and bile (Introduction; Aristotle, Sophistical Refutations 5, 167b1–5). Aloe and "not a food" are ours.

The fallacious rule gives "bile is sweet" from "yellow" alone.
The shabah rule does not. Three examples show three independent steps
of the procedure that each block the fallacy: relevance, naqḍ and weighing.
-/

namespace Qiyas.Bile

/-! ## The fallacious rule -/

inductive Thing where
  | honey
  | bile

inductive Pred where
  | yellow
  | sweet

/-- The fallacious rule: if two things share one predicate, the first has every predicate of the second -/
def FallaciousRule (P : Thing → Pred → Prop) : Prop :=
  ∀ x y p q, P x p → P y p → P y q → P x q

/-- The fallacious rule gives "bile is sweet" -/
theorem fallacy_bile_sweet (P : Thing → Pred → Prop)
    (hRule : FallaciousRule P)
    (hHoneyYellow : P .honey .yellow)
    (hBileYellow : P .bile .yellow)
    (hHoneySweet : P .honey .sweet) :
    P .bile .sweet :=
  hRule .bile .honey .yellow .sweet hBileYellow hHoneyYellow hHoneySweet

/-! ## The shabah rule: common data -/

inductive Mas where
  | taste

inductive Root where
  | honey
  | aloe

inductive Branch where
  | bile

inductive Ruling where
  | sweet
  | bitter
  deriving DecidableEq

inductive Property where
  | yellow
  | notFood

/-- The ruling of each root -/
def ruling : Mas → Root → Ruling
  | .taste, .honey => .sweet
  | .taste, .aloe  => .bitter

/-- The properties that bile shares with each root -/
def shared : Root → List Property
  | .honey => [.yellow]
  | .aloe  => [.yellow, .notFood]

/-! ## Example 1: relevance. For taste, colour does not count. -/

namespace Relevance

/-- The properties that count for each masʾala: colour does not count for taste -/
def relevant : Mas → Property → Bool
  | .taste, .yellow  => false
  | .taste, .notFood => true

/-- The shared properties that count -/
def relevantShared (c : Context Mas Branch) (a : Root) : List Property :=
  (shared a).filter (relevant c.mas)

/-- Similar = at least one relevant shared property -/
def similar (c : Context Mas Branch) (a : Root) : Prop :=
  relevantShared c a ≠ []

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

/-- Weigh by the number of relevant shared properties -/
def t : Tarjih Mas Root Branch :=
  fun c a b => (relevantShared c a).length ≤ (relevantShared c b).length

/-- Aloe is admissible -/
theorem aloe_admissible : Admissible s ⟨.bile, .taste⟩ .aloe := by
  refine ⟨?_, ?_⟩
  · simp [similar, relevantShared, shared, relevant]
  · simp [naqd]

/-- Honey shares only colour, so it is not similar for taste -/
theorem honey_not_similar : ¬ s.Similar ⟨.bile, .taste⟩ .honey := by
  simp [similar, relevantShared, shared, relevant]

/-- Honey is not admissible -/
theorem honey_not_admissible : ¬ Admissible s ⟨.bile, .taste⟩ .honey := by
  intro hAdm
  obtain ⟨hSim, -⟩ := hAdm
  exact honey_not_similar hSim

/-- Aloe is preferred because it is the only admissible root -/
theorem aloe_preferred : PreferredRootFor s t ⟨.bile, .taste⟩ .aloe := by
  have hOnly : ∀ b, Admissible s ⟨.bile, .taste⟩ b → b = .aloe := by
    intro b hAdm
    cases b with
    | honey => exact absurd hAdm honey_not_admissible
    | aloe  => rfl
  exact preferred_of_only aloe_admissible hOnly

/-- "Bitter" is ẓannī for bile -/
theorem bile_bitter : Zann s t ⟨.bile, .taste⟩ .bitter := by
  exact zann_of_preferred aloe_preferred

/-- "Sweet" is not ẓannī for bile -/
theorem bile_not_sweet : ¬ Zann s t ⟨.bile, .taste⟩ .sweet := by
  apply not_zann_of
  intro a hp
  cases a with
  | honey =>
    obtain ⟨hAdm, -⟩ := hp
    exact absurd hAdm honey_not_admissible
  | aloe => simp [ruling]

end Relevance

/-! ## Example 2: naqḍ. Taste needs an edible thing; honey is a food, bile is not. -/

namespace NaqdCase

/-- Similar = at least one shared property -/
def similar (_ : Context Mas Branch) (a : Root) : Prop :=
  shared a ≠ []

/-- Honey has a naqḍ: taste needs an edible thing (our naqḍ) -/
def naqd : Context Mas Branch → Root → Prop
  | _, .honey => True
  | _, .aloe  => False

def s : Shabah Mas Root Branch Ruling where
  ruling  := ruling
  Similar := similar
  Naqd    := naqd

@[simp] theorem s_ruling (m : Mas) (a : Root) : s.ruling m a = ruling m a := rfl
@[simp] theorem s_similar (c : Context Mas Branch) (a : Root) : s.Similar c a = similar c a := rfl
@[simp] theorem s_naqd (c : Context Mas Branch) (a : Root) : s.Naqd c a = naqd c a := rfl

/-- Weigh by the number of shared properties -/
def t : Tarjih Mas Root Branch :=
  fun _ a b => (shared a).length ≤ (shared b).length

/-- Aloe is admissible -/
theorem aloe_admissible : Admissible s ⟨.bile, .taste⟩ .aloe := by
  refine ⟨?_, ?_⟩
  · simp [similar, shared]
  · simp [naqd]

/-- Honey has a naqḍ -/
theorem honey_has_naqd : s.Naqd ⟨.bile, .taste⟩ .honey := by
  simp [naqd]

/-- Aloe is preferred because it is the only admissible root -/
theorem aloe_preferred : PreferredRootFor s t ⟨.bile, .taste⟩ .aloe := by
  have hOnly : ∀ b, Admissible s ⟨.bile, .taste⟩ b → b = .aloe := by
    intro b hAdm
    cases b with
    | honey => exact absurd hAdm (not_admissible_of_naqd honey_has_naqd)
    | aloe  => rfl
  exact preferred_of_only aloe_admissible hOnly

/-- "Bitter" is ẓannī for bile -/
theorem bile_bitter : Zann s t ⟨.bile, .taste⟩ .bitter := by
  exact zann_of_preferred aloe_preferred

/-- "Sweet" is not ẓannī for bile -/
theorem bile_not_sweet : ¬ Zann s t ⟨.bile, .taste⟩ .sweet := by
  apply not_zann_of
  intro a hp
  cases a with
  | honey => exact absurd hp (naqd_dominance honey_has_naqd)
  | aloe  => simp [ruling]

end NaqdCase

/-! ## Example 3: weighing. Honey is a candidate, but aloe shares more with bile. -/

namespace Weighing

/-- Similar = at least one shared property -/
def similar (_ : Context Mas Branch) (a : Root) : Prop :=
  shared a ≠ []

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

/-- Weigh by the number of shared properties -/
def t : Tarjih Mas Root Branch :=
  fun _ a b => (shared a).length ≤ (shared b).length

/-- Both roots are admissible -/
theorem admissible (a : Root) : Admissible s ⟨.bile, .taste⟩ a := by
  refine ⟨?_, ?_⟩
  · cases a <;> simp [similar, shared]
  · simp [naqd]

/-- Aloe outweighs honey strictly (2 shared properties against 1) -/
theorem honey_lt_aloe : lt t ⟨.bile, .taste⟩ .honey .aloe := by
  simp [lt, t, shared]

/-- Aloe is preferred -/
theorem aloe_preferred : PreferredRootFor s t ⟨.bile, .taste⟩ .aloe := by
  have hTop : ∀ b, Admissible s ⟨.bile, .taste⟩ b → t ⟨.bile, .taste⟩ b .aloe := by
    intro b _
    cases b <;> simp [t, shared]
  exact preferred_of_top (admissible .aloe) hTop

/-- "Bitter" is ẓannī for bile -/
theorem bile_bitter : Zann s t ⟨.bile, .taste⟩ .bitter := by
  exact zann_of_preferred aloe_preferred

/-- "Sweet" is not ẓannī for bile -/
theorem bile_not_sweet : ¬ Zann s t ⟨.bile, .taste⟩ .sweet := by
  apply not_zann_of
  intro a hp
  cases a with
  | honey =>
    obtain ⟨-, hMax⟩ := hp
    exact absurd honey_lt_aloe (hMax .aloe (admissible .aloe))
  | aloe => simp [ruling]

/-- Without comparison, "sweet" follows; with the shabah rule, it does not (§2) -/
theorem comparison_blocks_sweet :
    ArbitraryZann s ⟨.bile, .taste⟩ .sweet ∧
    ¬ Zann s t ⟨.bile, .taste⟩ .sweet := by
  constructor
  · exact ⟨Root.honey, admissible .honey, rfl⟩
  · exact bile_not_sweet

end Weighing

/-! ## Dialogues (not in the paper; aloe and its data are ours) -/

def rootText : Root → String
  | .honey => "honey"
  | .aloe  => "aloe"

def rulingText : Ruling → String
  | .sweet  => "sweet"
  | .bitter => "bitter"

def propertyText : Property → String
  | .yellow  => "is yellow"
  | .notFood => "is not a food"

def relevanceDialogue : CaseDialogue Relevance.s Relevance.t ⟨.bile, .taste⟩ where
  id            := "bile.relevance"
  question      := "Is bile sweet, like honey? (colour is not relevant to taste)"
  ruling        := .bitter
  justification := Justification.ofPreferred (a := Root.aloe) Relevance.aloe_preferred
  cite          := (citation% Relevance.aloe_preferred)
  blocked       :=
    [Blocked.ofInadmissible (citation% Relevance.honey_not_admissible) Relevance.honey_not_admissible]
  facts         := fun a => (Relevance.relevantShared ⟨.bile, .taste⟩ a).map propertyText

def naqdDialogue : CaseDialogue NaqdCase.s NaqdCase.t ⟨.bile, .taste⟩ where
  id            := "bile.naqd"
  question      := "Is bile sweet, like honey? (taste needs an edible thing)"
  ruling        := .bitter
  justification := Justification.ofPreferred (a := Root.aloe) NaqdCase.aloe_preferred
  cite          := (citation% NaqdCase.aloe_preferred)
  blocked       := [Blocked.ofNaqd (citation% NaqdCase.honey_has_naqd) NaqdCase.honey_has_naqd]
  facts         := fun a => (shared a).map propertyText

def weighingDialogue : CaseDialogue Weighing.s Weighing.t ⟨.bile, .taste⟩ where
  id            := "bile.weighing"
  question      := "Is bile sweet, like honey? (aloe shares more with bile)"
  ruling        := .bitter
  justification := Justification.ofPreferred (a := Root.aloe) Weighing.aloe_preferred
  cite          := (citation% Weighing.aloe_preferred)
  blocked       :=
    [Blocked.ofRival (citation% Weighing.honey_lt_aloe) (Weighing.admissible .aloe) Weighing.honey_lt_aloe]
  facts         := fun a => (shared a).map propertyText

def records : List Record :=
  [ relevanceDialogue.toRecord "bile" rootText rulingText,
    naqdDialogue.toRecord "bile" rootText rulingText,
    weighingDialogue.toRecord "bile" rootText rulingText ]

end Qiyas.Bile
