import Qiyas.Lemmas

namespace Qiyas

variable {Mas Asl Far Hukm : Type}

variable {S : Shabah Mas Asl Far Hukm} {le : Tarjih Mas Asl Far}
  {c : Context Mas Far} {a b x y : Asl} {h : Hukm}

/-- T1. Naqḍ dominance. A root with a naqḍ is never preferred,
    for every weighing method. Type I.1, p. 15. -/
theorem naqd_dominance :
    S.Naqd c a → ¬ PreferredRootFor S le c a := by
  intro hNaqd hPref
  obtain ⟨hAdm, -⟩ := hPref
  exact not_admissible_of_naqd hNaqd hAdm

/-- T4. Finite existence (taqsīm). A finite list of the admissible roots
    and a transitive, decidable weighing method give a preferred root.
    The witness is computed by `best_asl`. Fn 23, p. 16. -/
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

/-- T8. No-tie uniqueness. If each two admissible roots are strictly ordered,
    the preferred root is unique. Fn 47, p. 34. -/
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

/-- A system ignores the masʾala when its similarity, its naqḍ and the
    weighing method give the same result for each masʾala. -/
structure IgnoresMas (S : Shabah Mas Asl Far Hukm) (le : Tarjih Mas Asl Far) : Prop where
  similar : ∀ (x : Far) (m1 m2 : Mas) (a : Asl),
    S.Similar ⟨x, m1⟩ a ↔ S.Similar ⟨x, m2⟩ a
  naqd    : ∀ (x : Far) (m1 m2 : Mas) (a : Asl),
    S.Naqd ⟨x, m1⟩ a ↔ S.Naqd ⟨x, m2⟩ a
  tarjih  : ∀ (x : Far) (m1 m2 : Mas) (a b : Asl),
    le ⟨x, m1⟩ a b ↔ le ⟨x, m2⟩ a b

theorem admissible_transfer (hI : IgnoresMas S le) {x : Far} {m1 m2 : Mas}
    (hAdm : Admissible S ⟨x, m1⟩ a) :
    Admissible S ⟨x, m2⟩ a := by
  obtain ⟨hSim, hNoNaqd⟩ := hAdm
  refine ⟨?_, ?_⟩
  · exact (hI.similar x m1 m2 a).mp hSim
  · intro hNaqd
    exact hNoNaqd ((hI.naqd x m1 m2 a).mpr hNaqd)

theorem lt_transfer (hI : IgnoresMas S le) {x : Far} {m1 m2 : Mas}
    (hlt : lt le ⟨x, m1⟩ a b) :
    lt le ⟨x, m2⟩ a b := by
  obtain ⟨hab, hNotBa⟩ := hlt
  refine ⟨?_, ?_⟩
  · exact (hI.tarjih x m1 m2 a b).mp hab
  · intro hba
    exact hNotBa ((hI.tarjih x m1 m2 b a).mpr hba)

/-- T12. Carrier context, general part. If the system ignores the masʾala,
    a root that is preferred in one masʾala is preferred in every masʾala.
    So the masʾala cannot change which root is preferred. p. 14. -/
theorem preferred_transfer (hI : IgnoresMas S le) {x : Far} {m1 m2 : Mas}
    (hPref : PreferredRootFor S le ⟨x, m1⟩ a) :
    PreferredRootFor S le ⟨x, m2⟩ a := by
  obtain ⟨hAdm, hMax⟩ := hPref
  refine ⟨admissible_transfer hI hAdm, ?_⟩
  intro b hbAdm hlt
  have hbAdm1 : Admissible S ⟨x, m1⟩ b := admissible_transfer hI hbAdm
  have hlt1 : lt le ⟨x, m1⟩ a b := lt_transfer hI hlt
  exact hMax b hbAdm1 hlt1

/-- T6. Ibn Taymiyya, the form. The transfer is certain: it holds for every
    system and every weighing method, with no condition on the data.
    The ẓann comes only from the premise that the root is preferred. Fn 14, p. 9. -/
theorem transfer_is_certain (hp : PreferredRootFor S le c a) :
    Zann S le c (S.ruling c.mas a) :=
  zann_of_preferred hp

/-! ## Arbitrariness without comparison, p. 26 -/

/-- The rule without comparison: one admissible root is enough. -/
def ArbitraryZann (S : Shabah Mas Asl Far Hukm)
    (c : Context Mas Far) (h : Hukm) : Prop :=
  ∃ a, Admissible S c a ∧ S.ruling c.mas a = h

/-- Each shabah result is also a result of the rule without comparison.
    So the comparison only removes results. -/
theorem arbitrary_of_zann (hz : Zann S le c h) :
    ArbitraryZann S c h := by
  obtain ⟨a, hPref, hRuling⟩ := hz
  obtain ⟨hAdm, -⟩ := hPref
  exact ⟨a, hAdm, hRuling⟩

/-- If every root is admissible, the rule without comparison gives the ruling
    of every root. p. 26. -/
theorem arbitrary_of_all_admissible
    (hAll : ∀ r, Admissible S c r) (r : Asl) :
    ArbitraryZann S c (S.ruling c.mas r) :=
  ⟨r, hAll r, rfl⟩

end Qiyas
