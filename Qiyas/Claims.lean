import Qiyas.Lemmas

namespace Qiyas

variable {Mas Asl Far Hukm : Type}

variable {S : Shabah Mas Asl Far Hukm} {le : Tarjih Mas Asl Far}
  {c : Context Mas Far} {a b x y : Asl} {h : Hukm}

/-! ## Selection -/

/-- A root with a naqḍ is never preferred, for every weighing method (type I.1) -/
theorem naqd_dominance :
    S.Naqd c a → ¬ PreferredRootFor S le c a := by
  intro hNaqd hPref
  obtain ⟨hAdm, -⟩ := hPref
  exact not_admissible_of_naqd hNaqd hAdm

/-- A finite list of the admissible roots and a transitive weighing method give a preferred root (taqsīm, fn 23) -/
theorem exists_preferred
    (hTrans : ∀ a b d, le c a b → le c b d → le c a d)
    [∀ a b, Decidable (le c a b)]
    (l : List Asl)
    (hList : ∀ a, Admissible S c a ↔ a ∈ l)
    (hNonEmp : l ≠ []) :
    ∃ x, PreferredRootFor S le c x := by
  cases l with
  | nil =>
    exact absurd rfl hNonEmp
  | cons m l =>
    refine ⟨best_asl le c m l, ⟨?_, ?_⟩⟩
    · apply (hList _).mpr
      exact best_mem le c m l
    · intro b hbAdm
      apply best_max hTrans m l b
      exact (hList b).mp hbAdm

/-- If each two different admissible roots are strictly ordered, the preferred root is unique (fn 47: the position that a tie cannot occur) -/
theorem preferred_unique [DecidableEq Asl]
    (hTotal : ∀ x y, Admissible S c x → Admissible S c y → x ≠ y →
      lt le c x y ∨ lt le c y x)
    (hx : PreferredRootFor S le c x)
    (hy : PreferredRootFor S le c y) :
    x = y := by
  obtain ⟨hxAdm, hxMax⟩ := hx
  obtain ⟨hyAdm, hyMax⟩ := hy
  by_cases hxy : x = y
  · exact hxy
  · rcases hTotal x y hxAdm hyAdm hxy with hlt | hlt
    · exact absurd hlt (hxMax y hyAdm)
    · exact absurd hlt (hyMax x hxAdm)

/-! ## Carrier context -/

/-- A system ignores the masʾala = similarity, naqḍ and weighing do not change when the masʾala changes -/
structure IgnoresMas (S : Shabah Mas Asl Far Hukm) (le : Tarjih Mas Asl Far) : Prop where
  similar : ∀ (x : Far) (m1 m2 : Mas) (a : Asl),
    S.Similar ⟨x, m1⟩ a ↔ S.Similar ⟨x, m2⟩ a
  naqd    : ∀ (x : Far) (m1 m2 : Mas) (a : Asl),
    S.Naqd ⟨x, m1⟩ a ↔ S.Naqd ⟨x, m2⟩ a
  tarjih  : ∀ (x : Far) (m1 m2 : Mas) (a b : Asl),
    le ⟨x, m1⟩ a b ↔ le ⟨x, m2⟩ a b

/-- If the system ignores the masʾala, a root admissible in one masʾala is admissible in another -/
theorem admissible_transfer (hI : IgnoresMas S le) {x : Far} {m1 m2 : Mas}
    (hAdm : Admissible S ⟨x, m1⟩ a) :
    Admissible S ⟨x, m2⟩ a := by
  obtain ⟨hSim, hNoNaqd⟩ := hAdm
  refine ⟨?_, ?_⟩
  · exact (hI.similar x m1 m2 a).mp hSim
  · intro hNaqd
    exact hNoNaqd ((hI.naqd x m1 m2 a).mpr hNaqd)

/-- If the system ignores the masʾala, `lt` in one masʾala gives `lt` in another -/
theorem lt_transfer (hI : IgnoresMas S le) {x : Far} {m1 m2 : Mas}
    (hlt : lt le ⟨x, m1⟩ a b) :
    lt le ⟨x, m2⟩ a b := by
  obtain ⟨hab, hNotBa⟩ := hlt
  refine ⟨?_, ?_⟩
  · exact (hI.tarjih x m1 m2 a b).mp hab
  · intro hba
    exact hNotBa ((hI.tarjih x m1 m2 b a).mpr hba)

/-- If the system ignores the masʾala, a root preferred in one masʾala is preferred in every masʾala (§1, carrier context) -/
theorem preferred_transfer (hI : IgnoresMas S le) {x : Far} {m1 m2 : Mas}
    (hPref : PreferredRootFor S le ⟨x, m1⟩ a) :
    PreferredRootFor S le ⟨x, m2⟩ a := by
  obtain ⟨hAdm, hMax⟩ := hPref
  refine ⟨admissible_transfer hI hAdm, ?_⟩
  intro b hbAdm hlt
  have hbAdm1 : Admissible S ⟨x, m1⟩ b := admissible_transfer hI hbAdm
  have hlt1 : lt le ⟨x, m1⟩ a b := lt_transfer hI hlt
  exact hMax b hbAdm1 hlt1

/-! ## Ẓann -/

/-- A preferred root gives its ruling with ẓannī force. In this model this holds by the definition of `Zann`. The substantive form of Ibn Taymiyya's point (fn 14), that the ẓann comes from the premises and not from the form of the inference, is shown by `Slave.naqd_changes_zann` and `Slave.weighing_changes_zann`. -/
theorem transfer_is_certain (hp : PreferredRootFor S le c a) :
    Zann S le c (S.ruling c.mas a) :=
  zann_of_preferred hp

/-! ## Arbitrariness without comparison (§2) -/

/-- Ruling without comparison = some admissible root has that ruling -/
def ArbitraryZann (S : Shabah Mas Asl Far Hukm)
    (c : Context Mas Far) (h : Hukm) : Prop :=
  ∃ a, Admissible S c a ∧ S.ruling c.mas a = h

/-- Each ẓannī ruling is also a ruling without comparison, so comparison only removes rulings -/
theorem arbitrary_of_zann (hz : Zann S le c h) :
    ArbitraryZann S c h := by
  obtain ⟨a, hPref, hRuling⟩ := hz
  obtain ⟨hAdm, -⟩ := hPref
  exact ⟨a, hAdm, hRuling⟩

/-- If every root is admissible, the ruling of every root is a ruling without comparison -/
theorem arbitrary_of_all_admissible
    (hAll : ∀ r, Admissible S c r) (r : Asl) :
    ArbitraryZann S c (S.ruling c.mas r) :=
  ⟨r, hAll r, rfl⟩

end Qiyas
