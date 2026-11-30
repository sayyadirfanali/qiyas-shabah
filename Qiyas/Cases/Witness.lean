import Qiyas.Dialogue

namespace Qiyas.Witness

inductive Mas where
  | testimony

inductive Root where
  | adl
  | fasiq

structure Branch where
  obedience    : Nat
  disobedience : Nat

inductive Ruling where
  | accept
  | reject
  deriving DecidableEq

def ruling : Mas → Root → Ruling
  | .testimony, .adl   => .accept
  | .testimony, .fasiq => .reject

def score : Context Mas Branch → Root → Nat
  | c, .adl   => c.far.obedience
  | c, .fasiq => c.far.disobedience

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

theorem adl_admissible (w : Branch) (hPos : 0 < w.obedience) :
    Admissible s ⟨w, .testimony⟩ .adl :=
  admissible_of_pos (by simp only [score]; omega)

theorem fasiq_admissible (w : Branch) (hPos : 0 < w.disobedience) :
    Admissible s ⟨w, .testimony⟩ .fasiq :=
  admissible_of_pos (by simp only [score]; omega)

theorem adl_preferred (w : Branch)
    (hPos : 0 < w.obedience) (hGe : w.disobedience ≤ w.obedience) :
    PreferredRootFor s t ⟨w, .testimony⟩ .adl := by
  have hTop : ∀ b, Admissible s ⟨w, .testimony⟩ b → t ⟨w, .testimony⟩ b .adl := by
    intro b _
    cases b <;> simp [t, score] <;> omega
  exact preferred_of_top (adl_admissible w hPos) hTop

theorem fasiq_preferred (w : Branch)
    (hPos : 0 < w.disobedience) (hGe : w.obedience ≤ w.disobedience) :
    PreferredRootFor s t ⟨w, .testimony⟩ .fasiq := by
  have hTop : ∀ b, Admissible s ⟨w, .testimony⟩ b → t ⟨w, .testimony⟩ b .fasiq := by
    intro b _
    cases b <;> simp [t, score] <;> omega
  exact preferred_of_top (fasiq_admissible w hPos) hTop

theorem fasiq_lt_adl (w : Branch) (h : w.disobedience < w.obedience) :
    lt t ⟨w, .testimony⟩ .fasiq .adl := by
  refine ⟨?_, ?_⟩
  · simp only [t, score]
    omega
  · simp only [t, score]
    omega

theorem adl_lt_fasiq (w : Branch) (h : w.obedience < w.disobedience) :
    lt t ⟨w, .testimony⟩ .adl .fasiq := by
  refine ⟨?_, ?_⟩
  · simp only [t, score]
    omega
  · simp only [t, score]
    omega

theorem witness_accepted (w : Branch) (h : w.disobedience < w.obedience) :
    Zann s t ⟨w, .testimony⟩ .accept := by
  exact zann_of_preferred (adl_preferred w (by omega) (by omega))

theorem witness_rejected (w : Branch) (h : w.obedience < w.disobedience) :
    Zann s t ⟨w, .testimony⟩ .reject := by
  exact zann_of_preferred (fasiq_preferred w (by omega) (by omega))

theorem witness_tie (w : Branch)
    (hPos : 0 < w.obedience) (hTie : w.obedience = w.disobedience) :
    Zann s t ⟨w, .testimony⟩ .accept ∧ Zann s t ⟨w, .testimony⟩ .reject := by
  constructor
  · exact zann_of_preferred (adl_preferred w hPos (by omega))
  · exact zann_of_preferred (fasiq_preferred w (by omega) (by omega))

/-- T7. Ikhtilāf. When obedience and disobedience are equal, "accept" and
    "reject" are both ẓannī, although they are different rulings.
    This is also the example for T6: ẓann does not combine two results,
    because the combination "accept and reject" cannot be followed. Fn 47, p. 34. -/
theorem ikhtilaf :
    ∃ w : Branch,
      Zann s t ⟨w, .testimony⟩ .accept ∧
      Zann s t ⟨w, .testimony⟩ .reject ∧
      Ruling.accept ≠ Ruling.reject :=
  ⟨⟨1, 1⟩,
   (witness_tie ⟨1, 1⟩ (by decide) rfl).1,
   (witness_tie ⟨1, 1⟩ (by decide) rfl).2,
   by decide⟩

/-! ## Dialogue, pp. 35–36 -/

def rootText : Root → String
  | .adl   => "just person"
  | .fasiq => "immoral person"

def rulingText : Ruling → String
  | .accept => "accept the testimony"
  | .reject => "reject the testimony"

def factsText : Root → List String
  | .adl   => ["has obedience"]
  | .fasiq => ["has disobedience"]

/-- An example witness whose obedience predominates. -/
def obedient : Branch := ⟨3, 1⟩

/-- An example witness whose disobedience predominates. -/
def disobedient : Branch := ⟨1, 3⟩

def obedientDialogue : CaseDialogue s t ⟨obedient, .testimony⟩ where
  id            := "witness.obedient"
  question      := "Should the court accept a witness whose obedience predominates?"
  ruling        := .accept
  justification :=
    Justification.ofPreferred (a := Root.adl) (adl_preferred obedient (by decide) (by decide))
  cite          := (citation% adl_preferred)
  blocked       :=
    [Blocked.ofRival (citation% fasiq_lt_adl)
      (adl_admissible obedient (by decide)) (fasiq_lt_adl obedient (by decide))]
  facts         := factsText

def disobedientDialogue : CaseDialogue s t ⟨disobedient, .testimony⟩ where
  id            := "witness.disobedient"
  question      := "Should the court accept a witness whose disobedience predominates?"
  ruling        := .reject
  justification :=
    Justification.ofPreferred (a := Root.fasiq) (fasiq_preferred disobedient (by decide) (by decide))
  cite          := (citation% fasiq_preferred)
  blocked       :=
    [Blocked.ofRival (citation% adl_lt_fasiq)
      (fasiq_admissible disobedient (by decide)) (adl_lt_fasiq disobedient (by decide))]
  facts         := factsText

def records : List Record :=
  [ obedientDialogue.toRecord "witness" rootText rulingText,
    disobedientDialogue.toRecord "witness" rootText rulingText ]

end Qiyas.Witness
