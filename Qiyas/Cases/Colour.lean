import Qiyas.Dialogue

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

def ruling : Mas → Root → Ruling
  | .effect, .black => .blackEffect
  | .effect, .white => .whiteEffect

namespace Mixed

structure Branch where
  black : Nat
  white : Nat

def score : Context Mas Branch → Root → Nat
  | c, .black => c.far.black
  | c, .white => c.far.white

def similar (c : Context Mas Branch) (a : Root) : Prop :=
  0 < score c a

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

theorem admissible_of_pos {c : Context Mas Branch} {a : Root}
    (h : 0 < score c a) : Admissible s c a := by
  refine ⟨?_, ?_⟩
  · simpa [similar] using h
  · simp [naqd]

theorem black_preferred (x : Branch)
    (hPos : 0 < x.black) (hGe : x.white ≤ x.black) :
    PreferredRootFor s t ⟨x, .effect⟩ .black := by
  have hTop : ∀ b, Admissible s ⟨x, .effect⟩ b → t ⟨x, .effect⟩ b .black := by
    intro b _
    cases b <;> simp [t, score] <;> omega
  exact preferred_of_top (admissible_of_pos (by simp only [score]; omega)) hTop

theorem white_preferred (x : Branch)
    (hPos : 0 < x.white) (hGe : x.black ≤ x.white) :
    PreferredRootFor s t ⟨x, .effect⟩ .white := by
  have hTop : ∀ b, Admissible s ⟨x, .effect⟩ b → t ⟨x, .effect⟩ b .white := by
    intro b _
    cases b <;> simp [t, score] <;> omega
  exact preferred_of_top (admissible_of_pos (by simp only [score]; omega)) hTop

theorem white_lt_black (x : Branch) (h : x.white < x.black) :
    lt t ⟨x, .effect⟩ .white .black := by
  refine ⟨?_, ?_⟩
  · simp only [t, score]
    omega
  · simp only [t, score]
    omega

theorem black_lt_white (x : Branch) (h : x.black < x.white) :
    lt t ⟨x, .effect⟩ .black .white := by
  refine ⟨?_, ?_⟩
  · simp only [t, score]
    omega
  · simp only [t, score]
    omega

theorem mostly_black (x : Branch) (h : x.white < x.black) :
    Zann s t ⟨x, .effect⟩ .blackEffect := by
  exact zann_of_preferred (black_preferred x (by omega) (by omega))

theorem mostly_white (x : Branch) (h : x.black < x.white) :
    Zann s t ⟨x, .effect⟩ .whiteEffect := by
  exact zann_of_preferred (white_preferred x (by omega) (by omega))

end Mixed

namespace Green

structure Branch where
  lightness : Nat

def distance : Branch → Root → Nat
  | x, .black => x.lightness
  | x, .white => 10 - x.lightness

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
  fun c a b => distance c.far b ≤ distance c.far a

theorem admissible {c : Context Mas Branch} {a : Root} : Admissible s c a := by
  refine ⟨?_, ?_⟩ <;> simp [similar, naqd]

theorem black_preferred (x : Branch) (h : x.lightness < 5) :
    PreferredRootFor s t ⟨x, .effect⟩ .black := by
  have hTop : ∀ b, Admissible s ⟨x, .effect⟩ b → t ⟨x, .effect⟩ b .black := by
    intro b _
    cases b <;> simp [t, distance] <;> omega
  exact preferred_of_top admissible hTop

theorem closer_to_black (x : Branch) (h : x.lightness < 5) :
    Zann s t ⟨x, .effect⟩ .blackEffect := by
  exact zann_of_preferred (black_preferred x h)

def green : Branch := ⟨3⟩

theorem white_lt_black_green :
    lt t ⟨green, .effect⟩ .white .black := by
  simp [lt, t, distance, green]

theorem green_takes_black :
    Zann s t ⟨green, .effect⟩ .blackEffect :=
  closer_to_black green (by decide)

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
