import Qiyas.Dialogue

/-! Witness, type II.1 (predominance). al-Zarkashī 7:57; Young §25. Dialogue in §2.3. The amounts in the examples are ours. -/

namespace Qiyas.Witness

inductive Mas where
  | testimony

inductive Root where
  | adl
  | fasiq

/-- A witness = an amount of obedience and an amount of disobedience -/
structure Branch where
  obedience    : Nat
  disobedience : Nat

inductive Ruling where
  | accept
  | reject
  deriving DecidableEq

/-- The ruling of each root -/
def ruling : Mas → Root → Ruling
  | .testimony, .adl   => .accept
  | .testimony, .fasiq => .reject

/-- Weight of the ʿadl = obedience; weight of the fāsiq = disobedience -/
def score : Context Mas Branch → Root → Nat
  | c, .adl   => c.far.obedience
  | c, .fasiq => c.far.disobedience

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

/-- A witness with some obedience: the ʿadl is admissible -/
theorem adl_admissible (w : Branch) (hPos : 0 < w.obedience) :
    Admissible s ⟨w, .testimony⟩ .adl :=
  admissible_of_pos (by simp only [score]; omega)

/-- A witness with some disobedience: the fāsiq is admissible -/
theorem fasiq_admissible (w : Branch) (hPos : 0 < w.disobedience) :
    Admissible s ⟨w, .testimony⟩ .fasiq :=
  admissible_of_pos (by simp only [score]; omega)

/-- If obedience is above zero and not less than disobedience, the ʿadl is preferred -/
theorem adl_preferred (w : Branch)
    (hPos : 0 < w.obedience) (hGe : w.disobedience ≤ w.obedience) :
    PreferredRootFor s t ⟨w, .testimony⟩ .adl := by
  have hTop : ∀ b, Admissible s ⟨w, .testimony⟩ b → t ⟨w, .testimony⟩ b .adl := by
    intro b _
    cases b <;> simp [t, score] <;> omega
  exact preferred_of_top (adl_admissible w hPos) hTop

/-- If disobedience is above zero and not less than obedience, the fāsiq is preferred -/
theorem fasiq_preferred (w : Branch)
    (hPos : 0 < w.disobedience) (hGe : w.obedience ≤ w.disobedience) :
    PreferredRootFor s t ⟨w, .testimony⟩ .fasiq := by
  have hTop : ∀ b, Admissible s ⟨w, .testimony⟩ b → t ⟨w, .testimony⟩ b .fasiq := by
    intro b _
    cases b <;> simp [t, score] <;> omega
  exact preferred_of_top (fasiq_admissible w hPos) hTop

/-- More obedience than disobedience: the ʿadl outweighs the fāsiq strictly -/
theorem fasiq_lt_adl (w : Branch) (h : w.disobedience < w.obedience) :
    lt t ⟨w, .testimony⟩ .fasiq .adl := by
  refine ⟨?_, ?_⟩
  · simp only [t, score]
    omega
  · simp only [t, score]
    omega

/-- More disobedience than obedience: the fāsiq outweighs the ʿadl strictly -/
theorem adl_lt_fasiq (w : Branch) (h : w.obedience < w.disobedience) :
    lt t ⟨w, .testimony⟩ .adl .fasiq := by
  refine ⟨?_, ?_⟩
  · simp only [t, score]
    omega
  · simp only [t, score]
    omega

/-- More obedience than disobedience: "accept" is ẓannī -/
theorem witness_accepted (w : Branch) (h : w.disobedience < w.obedience) :
    Zann s t ⟨w, .testimony⟩ .accept := by
  exact zann_of_preferred (adl_preferred w (by omega) (by omega))

/-- More disobedience than obedience: "reject" is ẓannī -/
theorem witness_rejected (w : Branch) (h : w.obedience < w.disobedience) :
    Zann s t ⟨w, .testimony⟩ .reject := by
  exact zann_of_preferred (fasiq_preferred w (by omega) (by omega))

/-- In a tie, "accept" and "reject" are both ẓannī -/
theorem witness_tie (w : Branch)
    (hPos : 0 < w.obedience) (hTie : w.obedience = w.disobedience) :
    Zann s t ⟨w, .testimony⟩ .accept ∧ Zann s t ⟨w, .testimony⟩ .reject := by
  constructor
  · exact zann_of_preferred (adl_preferred w hPos (by omega))
  · exact zann_of_preferred (fasiq_preferred w (by omega) (by omega))

/-- In a tie, two different rulings are both ẓannī: several maximal candidates may coexist (§3). Contrast fn 47, which reports suspension of judgement, or the view that a tie cannot occur. -/
theorem tie_both_zann :
    ∃ w : Branch,
      Zann s t ⟨w, .testimony⟩ .accept ∧
      Zann s t ⟨w, .testimony⟩ .reject ∧
      Ruling.accept ≠ Ruling.reject :=
  ⟨⟨1, 1⟩,
   (witness_tie ⟨1, 1⟩ (by decide) rfl).1,
   (witness_tie ⟨1, 1⟩ (by decide) rfl).2,
   by decide⟩

/-! ## Dialogue (§2.3) -/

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
