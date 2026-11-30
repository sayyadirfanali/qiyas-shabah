import Qiyas.Dialogue

/-! Black and white.
`Mixed` is type II.1 (predominance): al-Zarkashī 7:56–57; Young §24.
`Green` is type II.2 (proximity): al-Zarkashī 7:58; Young §31.
The numbers are ours. -/

namespace Qiyas.Colour

inductive Mas where
  | effect

inductive Root where
  | black
  | white

inductive Ruling where
  | blackEffect
  | whiteEffect
  deriving DecidableEq

/-- The ruling of each root -/
def ruling : Mas → Root → Ruling
  | .effect, .black => .blackEffect
  | .effect, .white => .whiteEffect

namespace Mixed

/-- A mixture = an amount of black and an amount of white -/
structure Branch where
  black : Nat
  white : Nat

/-- Weight = the amount of that colour -/
def score : Context Mas Branch → Root → Nat
  | c, .black => c.far.black
  | c, .white => c.far.white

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

/-- If black is above zero and not less than white, black is preferred -/
theorem black_preferred (x : Branch)
    (hPos : 0 < x.black) (hGe : x.white ≤ x.black) :
    PreferredRootFor s t ⟨x, .effect⟩ .black := by
  have hTop : ∀ b, Admissible s ⟨x, .effect⟩ b → t ⟨x, .effect⟩ b .black := by
    intro b _
    cases b <;> simp [t, score] <;> omega
  exact preferred_of_top (admissible_of_pos (by simp only [score]; omega)) hTop

/-- If white is above zero and not less than black, white is preferred -/
theorem white_preferred (x : Branch)
    (hPos : 0 < x.white) (hGe : x.black ≤ x.white) :
    PreferredRootFor s t ⟨x, .effect⟩ .white := by
  have hTop : ∀ b, Admissible s ⟨x, .effect⟩ b → t ⟨x, .effect⟩ b .white := by
    intro b _
    cases b <;> simp [t, score] <;> omega
  exact preferred_of_top (admissible_of_pos (by simp only [score]; omega)) hTop

/-- More black than white: black outweighs white strictly -/
theorem white_lt_black (x : Branch) (h : x.white < x.black) :
    lt t ⟨x, .effect⟩ .white .black := by
  refine ⟨?_, ?_⟩
  · simp only [t, score]
    omega
  · simp only [t, score]
    omega

/-- More white than black: white outweighs black strictly -/
theorem black_lt_white (x : Branch) (h : x.black < x.white) :
    lt t ⟨x, .effect⟩ .black .white := by
  refine ⟨?_, ?_⟩
  · simp only [t, score]
    omega
  · simp only [t, score]
    omega

/-- More black than white: the effect of black is ẓannī -/
theorem mostly_black (x : Branch) (h : x.white < x.black) :
    Zann s t ⟨x, .effect⟩ .blackEffect := by
  exact zann_of_preferred (black_preferred x (by omega) (by omega))

/-- More white than black: the effect of white is ẓannī -/
theorem mostly_white (x : Branch) (h : x.black < x.white) :
    Zann s t ⟨x, .effect⟩ .whiteEffect := by
  exact zann_of_preferred (white_preferred x (by omega) (by omega))

end Mixed

namespace Green

/-- A colour = its lightness, from 0 (black) to 10 (white) -/
structure Branch where
  lightness : Nat

/-- The distance from the colour to black and to white -/
def distance : Branch → Root → Nat
  | x, .black => x.lightness
  | x, .white => 10 - x.lightness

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

/-- Weigh by closeness: the nearer root weighs more -/
def t : Tarjih Mas Root Branch :=
  fun c a b => distance c.far b ≤ distance c.far a

/-- Every root is admissible -/
theorem admissible {c : Context Mas Branch} {a : Root} : Admissible s c a := by
  refine ⟨?_, ?_⟩ <;> simp [similar, naqd]

/-- Lightness below 5: black is preferred -/
theorem black_preferred (x : Branch) (h : x.lightness < 5) :
    PreferredRootFor s t ⟨x, .effect⟩ .black := by
  have hTop : ∀ b, Admissible s ⟨x, .effect⟩ b → t ⟨x, .effect⟩ b .black := by
    intro b _
    cases b <;> simp [t, distance] <;> omega
  exact preferred_of_top admissible hTop

/-- Lightness below 5: the effect of black is ẓannī -/
theorem closer_to_black (x : Branch) (h : x.lightness < 5) :
    Zann s t ⟨x, .effect⟩ .blackEffect := by
  exact zann_of_preferred (black_preferred x h)

/-- Green = lightness 3 (our number); §2.3 uses only the relation aqrab and leaves luminosity out -/
def green : Branch := ⟨3⟩

/-- For green, black outweighs white strictly -/
theorem white_lt_black_green :
    lt t ⟨green, .effect⟩ .white .black := by
  simp [lt, t, distance, green]

/-- For green, the effect of black is ẓannī -/
theorem green_takes_black :
    Zann s t ⟨green, .effect⟩ .blackEffect :=
  closer_to_black green (by decide)

/-- For green, the effect of white is not ẓannī -/
theorem green_not_white :
    ¬ Zann s t ⟨green, .effect⟩ .whiteEffect := by
  apply not_zann_of
  intro a hp
  cases a with
  | black => simp [ruling]
  | white =>
    obtain ⟨-, hMax⟩ := hp
    exact absurd white_lt_black_green (hMax .black admissible)

end Green

/-! ## Dialogues (not in the paper) -/

def rootText : Root → String
  | .black => "black"
  | .white => "white"

def rulingText : Ruling → String
  | .blackEffect => "the effect of black"
  | .whiteEffect => "the effect of white"

/-- An example mixture with more black than white. -/
def mostlyBlack : Mixed.Branch := ⟨3, 1⟩

def mixedDialogue : CaseDialogue Mixed.s Mixed.t ⟨mostlyBlack, .effect⟩ where
  id            := "colour.mixed"
  question      := "Which effect does a mixture with more black than white have?"
  ruling        := .blackEffect
  justification :=
    Justification.ofPreferred (a := Root.black)
      (Mixed.black_preferred mostlyBlack (by decide) (by decide))
  cite          := (citation% Mixed.black_preferred)
  blocked       :=
    [Blocked.ofRival (citation% Mixed.white_lt_black)
      (Mixed.admissible_of_pos (by decide)) (Mixed.white_lt_black mostlyBlack (by decide))]
  facts         := fun
    | .black => ["contains black"]
    | .white => ["contains white"]

def greenDialogue : CaseDialogue Green.s Green.t ⟨Green.green, .effect⟩ where
  id            := "colour.green"
  question      := "Which effect does green have?"
  ruling        := .blackEffect
  justification :=
    Justification.ofPreferred (a := Root.black) (Green.black_preferred Green.green (by decide))
  cite          := (citation% Green.black_preferred)
  blocked       :=
    [Blocked.ofRival (citation% Green.white_lt_black_green) Green.admissible Green.white_lt_black_green]
  facts         := fun
    | .black => ["is closer to green"]
    | .white => ["is further from green"]

def records : List Record :=
  [ mixedDialogue.toRecord "colour" rootText rulingText,
    greenDialogue.toRecord "colour" rootText rulingText ]

end Qiyas.Colour
