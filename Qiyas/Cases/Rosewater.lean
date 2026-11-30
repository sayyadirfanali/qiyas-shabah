import Qiyas.Dialogue

/-! Rosewater, type II.1 (predominance). al-Zarkashī 7:57–58; Young §§26–28. The amounts in the examples are ours. -/

namespace Qiyas.Rosewater

inductive Mas where
  | purification

inductive Root where
  | water
  | rosewater

/-- A mixture = an amount of water and an amount of rosewater -/
structure Branch where
  water     : Nat
  rosewater : Nat

inductive Ruling where
  | purifying
  | nonPurifying
  deriving DecidableEq

/-- The ruling of each root -/
def ruling : Mas → Root → Ruling
  | .purification, .water     => .purifying
  | .purification, .rosewater => .nonPurifying

/-- Weight = the amount of that liquid in the mixture -/
def score : Context Mas Branch → Root → Nat
  | c, .water     => c.far.water
  | c, .rosewater => c.far.rosewater

/-- Similar = weight above zero -/
def similar (c : Context Mas Branch) (a : Root) : Prop :=
  0 < score c a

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

/-- A root with weight above zero is admissible -/
theorem admissible_of_pos {c : Context Mas Branch} {a : Root}
    (h : 0 < score c a) : Admissible s c a := by
  refine ⟨?_, ?_⟩
  · simpa [similar] using h
  · simp [naqd]

/-- If water is above zero and not less than rosewater, water is preferred -/
theorem water_preferred (x : Branch)
    (hPos : 0 < x.water) (hGe : x.rosewater ≤ x.water) :
    PreferredRootFor s t ⟨x, .purification⟩ .water := by
  have hTop : ∀ b, Admissible s ⟨x, .purification⟩ b →
      t ⟨x, .purification⟩ b .water := by
    intro b _
    cases b <;> simp [t, score] <;> omega
  exact preferred_of_top (admissible_of_pos (by simp only [score]; omega)) hTop

/-- If rosewater is above zero and not less than water, rosewater is preferred -/
theorem rosewater_preferred (x : Branch)
    (hPos : 0 < x.rosewater) (hGe : x.water ≤ x.rosewater) :
    PreferredRootFor s t ⟨x, .purification⟩ .rosewater := by
  have hTop : ∀ b, Admissible s ⟨x, .purification⟩ b →
      t ⟨x, .purification⟩ b .rosewater := by
    intro b _
    cases b <;> simp [t, score] <;> omega
  exact preferred_of_top (admissible_of_pos (by simp only [score]; omega)) hTop

/-- More water than rosewater: water outweighs rosewater strictly -/
theorem rosewater_lt_water (x : Branch) (h : x.rosewater < x.water) :
    lt t ⟨x, .purification⟩ .rosewater .water := by
  refine ⟨?_, ?_⟩
  · simp only [t, score]
    omega
  · simp only [t, score]
    omega

/-- More rosewater than water: rosewater outweighs water strictly -/
theorem water_lt_rosewater (x : Branch) (h : x.water < x.rosewater) :
    lt t ⟨x, .purification⟩ .water .rosewater := by
  refine ⟨?_, ?_⟩
  · simp only [t, score]
    omega
  · simp only [t, score]
    omega

/-- More water than rosewater: "purifying" is ẓannī -/
theorem mixture_purifying (x : Branch) (h : x.rosewater < x.water) :
    Zann s t ⟨x, .purification⟩ .purifying := by
  exact zann_of_preferred (water_preferred x (by omega) (by omega))

/-- More rosewater than water: "not purifying" is ẓannī -/
theorem mixture_nonPurifying (x : Branch) (h : x.water < x.rosewater) :
    Zann s t ⟨x, .purification⟩ .nonPurifying := by
  exact zann_of_preferred (rosewater_preferred x (by omega) (by omega))

/-! ## Dialogue (not in the paper; it follows the pattern of the witness) -/

def rootText : Root → String
  | .water     => "water"
  | .rosewater => "rosewater"

def rulingText : Ruling → String
  | .purifying    => "purifying"
  | .nonPurifying => "not purifying"

def factsText : Root → List String
  | .water     => ["contains water"]
  | .rosewater => ["contains rosewater"]

/-- An example mixture with more water than rosewater. -/
def mostlyWater : Branch := ⟨3, 1⟩

/-- An example mixture with more rosewater than water. -/
def mostlyRosewater : Branch := ⟨1, 3⟩

def mostlyWaterDialogue : CaseDialogue s t ⟨mostlyWater, .purification⟩ where
  id            := "rosewater.mostlyWater"
  question      := "Is a mixture with more water than rosewater purifying?"
  ruling        := .purifying
  justification :=
    Justification.ofPreferred (a := Root.water) (water_preferred mostlyWater (by decide) (by decide))
  cite          := (citation% water_preferred)
  blocked       :=
    [Blocked.ofRival (citation% rosewater_lt_water)
      (admissible_of_pos (by decide)) (rosewater_lt_water mostlyWater (by decide))]
  facts         := factsText

def mostlyRosewaterDialogue : CaseDialogue s t ⟨mostlyRosewater, .purification⟩ where
  id            := "rosewater.mostlyRosewater"
  question      := "Is a mixture with more rosewater than water purifying?"
  ruling        := .nonPurifying
  justification :=
    Justification.ofPreferred (a := Root.rosewater)
      (rosewater_preferred mostlyRosewater (by decide) (by decide))
  cite          := (citation% rosewater_preferred)
  blocked       :=
    [Blocked.ofRival (citation% water_lt_rosewater)
      (admissible_of_pos (by decide)) (water_lt_rosewater mostlyRosewater (by decide))]
  facts         := factsText

def records : List Record :=
  [ mostlyWaterDialogue.toRecord "rosewater" rootText rulingText,
    mostlyRosewaterDialogue.toRecord "rosewater" rootText rulingText ]

end Qiyas.Rosewater
