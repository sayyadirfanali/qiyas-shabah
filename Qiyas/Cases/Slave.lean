import Qiyas.Dialogue

/-!
Slave. Ownership is type I.1 (naqḍ). Limb injury is type I.2 (count).
al-Zarkashī 7:56; Young §§17–20. Dialogues in §2.2.
The counts 3 (free person) and 2 (beast) follow the limb-injury dialogue.
-/

namespace Qiyas.Slave

inductive Mas where
  | ownership
  | limbInjury

inductive Root where
  | freePerson
  | beast

inductive Branch where
  | slave

inductive Ruling where
  | canOwn
  | cannotOwn
  | diya
  | propertyValue

/-- The ruling of each root in each masʾala -/
def ruling : Mas → Root → Ruling
  | .ownership,  .freePerson => .canOwn
  | .ownership,  .beast      => .cannotOwn
  | .limbInjury, .freePerson => .diya
  | .limbInjury, .beast      => .propertyValue

inductive Indicator where
  | human
  | addressed
  | retaliationExpiation
  | owned
  | selfInherited

/-- The indicators that the slave shares with each root -/
def shared : Context Mas Branch → Root → List Indicator
  | ⟨.slave, _⟩, .freePerson => [.human, .addressed, .retaliationExpiation]
  | ⟨.slave, _⟩, .beast      => [.owned, .selfInherited]

/-- Similar = at least one shared indicator -/
def similar (c : Context Mas Branch) (a : Root) : Prop :=
  shared c a ≠ []

/-- The free person has a naqḍ in ownership only: the slave does not inherit -/
def naqd : Context Mas Branch → Root → Prop
  | ⟨.slave, .ownership⟩,  .freePerson => True
  | ⟨.slave, .ownership⟩,  .beast      => False
  | ⟨.slave, .limbInjury⟩, .freePerson => False
  | ⟨.slave, .limbInjury⟩, .beast      => False

def s : Shabah Mas Root Branch Ruling where
  ruling  := ruling
  Similar := similar
  Naqd    := naqd

@[simp] theorem s_ruling (m : Mas) (a : Root) : s.ruling m a = ruling m a := rfl
@[simp] theorem s_similar (c : Context Mas Branch) (a : Root) : s.Similar c a = similar c a := rfl
@[simp] theorem s_naqd (c : Context Mas Branch) (a : Root) : s.Naqd c a = naqd c a := rfl

/-- Weight = the number of shared indicators -/
def score (c : Context Mas Branch) (a : Root) : Nat :=
  (shared c a).length

/-- Weigh by the score -/
def t : Tarjih Mas Root Branch :=
  fun c a b => score c a ≤ score c b

/-! ## Ownership (type I.1): the naqḍ removes the free person -/

/-- In ownership, the beast is admissible -/
theorem beast_admissible_ownership :
    Admissible s ⟨.slave, .ownership⟩ .beast := by
  refine ⟨?_, ?_⟩
  · simp [similar, shared]
  · simp [naqd]

/-- In ownership, the free person has a naqḍ -/
theorem freePerson_has_naqd_ownership :
    s.Naqd ⟨.slave, .ownership⟩ .freePerson := by
  simp [naqd]

/-- In ownership, the beast is preferred because it is the only admissible root -/
theorem beast_preferred_ownership :
    PreferredRootFor s t ⟨.slave, .ownership⟩ .beast := by
  have hOnly : ∀ b, Admissible s ⟨.slave, .ownership⟩ b → b = .beast := by
    intro b hb
    cases b with
    | freePerson => exact absurd hb (not_admissible_of_naqd freePerson_has_naqd_ownership)
    | beast      => rfl
  exact preferred_of_only beast_admissible_ownership hOnly

/-- "Cannot own" is ẓannī for the slave -/
theorem slave_cannot_own :
    Zann s t ⟨.slave, .ownership⟩ .cannotOwn := by
  exact zann_of_preferred beast_preferred_ownership

/-- "Can own" is not ẓannī for the slave -/
theorem slave_not_can_own :
    ¬ Zann s t ⟨.slave, .ownership⟩ .canOwn := by
  apply not_zann_of
  intro a hp
  cases a with
  | freePerson => exact absurd hp (naqd_dominance freePerson_has_naqd_ownership)
  | beast      => simp [ruling]

/-! ## Limb injury (type I.2): the count decides -/

/-- In limb injury, the free person is admissible -/
theorem freePerson_admissible_limbInjury :
    Admissible s ⟨.slave, .limbInjury⟩ .freePerson := by
  refine ⟨?_, ?_⟩
  · simp [similar, shared]
  · simp [naqd]

/-- In limb injury, the free person outweighs the beast strictly (3 against 2) -/
theorem beast_lt_freePerson_limbInjury :
    lt t ⟨.slave, .limbInjury⟩ .beast .freePerson := by
  simp [lt, t, score, shared]

/-- In limb injury, the free person is preferred -/
theorem freePerson_preferred_limbInjury :
    PreferredRootFor s t ⟨.slave, .limbInjury⟩ .freePerson := by
  have hTop : ∀ b, Admissible s ⟨.slave, .limbInjury⟩ b →
      t ⟨.slave, .limbInjury⟩ b .freePerson := by
    intro b _
    cases b <;> simp [t, score, shared]
  exact preferred_of_top freePerson_admissible_limbInjury hTop

/-- "Diya" is ẓannī for the slave -/
theorem slave_gets_diya :
    Zann s t ⟨.slave, .limbInjury⟩ .diya := by
  exact zann_of_preferred freePerson_preferred_limbInjury

/-- "Property value" is not ẓannī for the slave -/
theorem slave_not_propertyValue :
    ¬ Zann s t ⟨.slave, .limbInjury⟩ .propertyValue := by
  apply not_zann_of
  intro a hp
  cases a with
  | freePerson => simp [ruling]
  | beast =>
    obtain ⟨-, hMax⟩ := hp
    exact absurd beast_lt_freePerson_limbInjury
      (hMax .freePerson freePerson_admissible_limbInjury)

/-! ## Carrier context -/

/-- No system that ignores the masʾala gives both slave verdicts: "cannot own" and not "property value" -/
theorem carrier_context_necessary
    (S : Shabah Mas Root Branch Ruling) (le : Tarjih Mas Root Branch)
    (hRuling : S.ruling = ruling) (hI : IgnoresMas S le) :
    ¬ (Zann S le ⟨.slave, .ownership⟩ .cannotOwn ∧
       ¬ Zann S le ⟨.slave, .limbInjury⟩ .propertyValue) := by
  rintro ⟨⟨a, hp, hr⟩, hn⟩
  cases a with
  | freePerson => simp [hRuling, ruling] at hr
  | beast =>
    exact hn ⟨.beast, preferred_transfer hI hp, by simp [hRuling, ruling]⟩

/-- The slave system therefore does not ignore the masʾala. -/
theorem slave_needs_context : ¬ IgnoresMas s t := fun hI =>
  carrier_context_necessary s t rfl hI ⟨slave_cannot_own, slave_not_propertyValue⟩

/-! ## Ibn Taymiyya: the ẓann comes from the premises (fn 14)

The form of the transfer is always the same (`transfer_is_certain`).
If one premise changes, the ẓannī result can change. -/

/-- The slave system without its naqḍ. Everything else is the same. -/
def sNoNaqd : Shabah Mas Root Branch Ruling :=
  { s with Naqd := fun _ _ => False }

/-- Without the naqḍ, "can own" is ẓannī; with the naqḍ, it is not -/
theorem naqd_changes_zann :
    Zann sNoNaqd t ⟨.slave, .ownership⟩ .canOwn ∧
    ¬ Zann s t ⟨.slave, .ownership⟩ .canOwn := by
  constructor
  · have hAdm : Admissible sNoNaqd ⟨.slave, .ownership⟩ .freePerson := by
      refine ⟨?_, ?_⟩
      · simp [sNoNaqd, similar, shared]
      · simp [sNoNaqd]
    have hTop : ∀ b, Admissible sNoNaqd ⟨.slave, .ownership⟩ b →
        t ⟨.slave, .ownership⟩ b .freePerson := by
      intro b _
      cases b <;> simp [t, score, shared]
    exact zann_of_preferred (preferred_of_top hAdm hTop)
  · exact slave_not_can_own

/-- Is the indicator "owned"? -/
def isOwned : Indicator → Bool
  | .owned => true
  | _      => false

/-- A second weighing method: it counts only the indicator "owned". -/
def ownedCount (c : Context Mas Branch) (a : Root) : Nat :=
  ((shared c a).filter isOwned).length

/-- Weigh by `ownedCount` -/
def tOwned : Tarjih Mas Root Branch :=
  fun c a b => ownedCount c a ≤ ownedCount c b

/-- With the count, the slave gets diya; with `tOwned`, he gets property value -/
theorem weighing_changes_zann :
    Zann s t ⟨.slave, .limbInjury⟩ .diya ∧
    Zann s tOwned ⟨.slave, .limbInjury⟩ .propertyValue := by
  constructor
  · exact slave_gets_diya
  · have hAdm : Admissible s ⟨.slave, .limbInjury⟩ .beast := by
      refine ⟨?_, ?_⟩
      · simp [similar, shared]
      · simp [naqd]
    have hTop : ∀ b, Admissible s ⟨.slave, .limbInjury⟩ b →
        tOwned ⟨.slave, .limbInjury⟩ b .beast := by
      intro b _
      cases b <;> simp [tOwned, ownedCount, shared, isOwned]
    exact zann_of_preferred (preferred_of_top hAdm hTop)

/-! ## Dialogues (§2.2) -/

def rootText : Root → String
  | .freePerson => "free person"
  | .beast      => "beast"

def rulingText : Ruling → String
  | .canOwn        => "can own property"
  | .cannotOwn     => "cannot own property"
  | .diya          => "diya (fixed blood-money)"
  | .propertyValue => "compensation of the property value"

def indicatorText : Indicator → String
  | .human                => "is human"
  | .addressed            => "is addressed by revelation"
  | .retaliationExpiation => "is subject to retaliation and expiation"
  | .owned                => "is owned"
  | .selfInherited        => "its self is inherited"

def ownershipDialogue : CaseDialogue s t ⟨.slave, .ownership⟩ where
  id            := "slave.ownership"
  question      := "Can the slave own property?"
  ruling        := .cannotOwn
  justification := Justification.ofPreferred (a := Root.beast) beast_preferred_ownership
  cite          := (citation% beast_preferred_ownership)
  blocked       :=
    [Blocked.ofNaqd (citation% freePerson_has_naqd_ownership) freePerson_has_naqd_ownership]
  facts         := fun a => (shared ⟨.slave, .ownership⟩ a).map indicatorText

def limbInjuryDialogue : CaseDialogue s t ⟨.slave, .limbInjury⟩ where
  id            := "slave.limbInjury"
  question      := "How is an injury to the slave's limb compensated?"
  ruling        := .diya
  justification :=
    Justification.ofPreferred (a := Root.freePerson) freePerson_preferred_limbInjury
  cite          := (citation% freePerson_preferred_limbInjury)
  blocked       :=
    [Blocked.ofRival (citation% beast_lt_freePerson_limbInjury)
      freePerson_admissible_limbInjury beast_lt_freePerson_limbInjury]
  facts         := fun a => (shared ⟨.slave, .limbInjury⟩ a).map indicatorText

def records : List Record :=
  [ ownershipDialogue.toRecord "slave" rootText rulingText,
    limbInjuryDialogue.toRecord "slave" rootText rulingText ]

end Qiyas.Slave
