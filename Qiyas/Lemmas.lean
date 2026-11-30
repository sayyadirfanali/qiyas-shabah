import Qiyas.Basic

namespace Qiyas

variable {Mas Asl Far Hukm : Type}

variable {S : Shabah Mas Asl Far Hukm} {le : Tarjih Mas Asl Far}
  {c : Context Mas Far} {a b x y : Asl} {h : Hukm}


/-- No root is strictly heavier than itself -/
theorem tarjih_lt_irrefl : ¬ lt le c a a := by
  rintro ⟨hp, hn⟩
  exact hn hp

/-- If the weighing method is transitive, then `lt` is transitive -/
theorem tarjih_lt_trans
    (hTrans : ∀ a b d, le c a b → le c b d → le c a d)
    {d : Asl} :
    lt le c a b → lt le c b d → lt le c a d := by
  rintro ⟨hab, hnba⟩ ⟨hbd, -⟩
  refine ⟨?_, ?_⟩
  · exact hTrans a b d hab hbd
  · intro hda
    exact hnba (hTrans b d a hbd hda)

/-- A root with a naqḍ is not admissible -/
theorem not_admissible_of_naqd :
    S.Naqd c a → ¬ Admissible S c a := by
  rintro hpq ⟨-, hnq⟩
  contradiction

/-- An admissible root that weighs at least as much as every admissible root is preferred -/
theorem preferred_of_top
    (hAdm : Admissible S c a)
    (hMax : ∀ b, Admissible S c b → le c b a) :
    PreferredRootFor S le c a := by
  refine ⟨hAdm, ?_⟩
  rintro b h ⟨-, hncba⟩
  exact hncba (hMax b h)

/-- The only admissible root is preferred -/
theorem preferred_of_only
    (hAdm : Admissible S c a)
    (hMax : ∀ b, Admissible S c b → b = a) :
    PreferredRootFor S le c a := by
  refine ⟨hAdm, ?_⟩
  intro b h
  rw [hMax b h]
  exact tarjih_lt_irrefl

/-- Go through the list and keep the current root until a strictly heavier root comes -/
def best_asl (le : Tarjih Mas Asl Far) (c : Context Mas Far)
    [∀ a b, Decidable (le c a b)] (m : Asl) : List Asl → Asl
  | []     => m
  | n :: l => best_asl le c (if le c m n ∧ ¬ le c n m then n else m) l

/-- `best_asl` returns a root from the list -/
theorem best_mem (le : Tarjih Mas Asl Far) (c : Context Mas Far)
    [∀ a b, Decidable (le c a b)] (m : Asl) (l : List Asl) :
    best_asl le c m l ∈ m :: l := by
  induction l generalizing m with
  | nil         => simp [best_asl]
  | cons n l ih =>
    simp only [best_asl]
    split
    · exact List.mem_cons_of_mem m (ih n)
    · have h := ih m
      simp only [List.mem_cons] at h ⊢
      rcases h with h | h <;> simp [h]

/-- `best_asl` returns the start root or a root strictly heavier than it -/
theorem best_ge
    (hTrans : ∀ a b d, le c a b → le c b d → le c a d)
    [∀ a b, Decidable (le c a b)] (m : Asl) (l : List Asl) :
    best_asl le c m l = m ∨ lt le c m (best_asl le c m l) := by
  induction l generalizing m with
  | nil =>
    left
    simp only [best_asl]
  | cons n l ih =>
    by_cases h : le c m n ∧ ¬ le c n m
    · rw [best_asl, ite_eq_left h]
      right
      have hlt : lt le c m n := h
      rcases ih n with hn | hn
      · rw [hn]
        exact hlt
      · exact tarjih_lt_trans hTrans hlt hn
    · rw [best_asl, ite_eq_right h]
      exact ih m

/-- No root in the list is strictly heavier than the result of `best_asl` -/
theorem best_max
    (hTrans : ∀ a b d, le c a b → le c b d → le c a d)
    [∀ a b, Decidable (le c a b)] (m : Asl) (l : List Asl) :
    ∀ z ∈ m :: l, ¬ lt le c (best_asl le c m l) z := by
  induction l generalizing m with
  | nil =>
    intro z hz
    simp only [List.mem_singleton] at hz
    rw [hz, best_asl]
    exact tarjih_lt_irrefl
  | cons n l ih =>
    intro z hz
    simp only [List.mem_cons] at hz
    by_cases h : le c m n ∧ ¬ le c n m
    · rw [best_asl, ite_eq_left h]
      have hlt : lt le c m n := h
      rcases hz with hz | hz | hz
      · rw [hz]
        intro hrm
        exact ih n n (by simp) (tarjih_lt_trans hTrans hrm hlt)
      · rw [hz]
        exact ih n n (by simp)
      · exact ih n z (by simp [hz])
    · rw [best_asl, ite_eq_right h]
      have hnlt : ¬ lt le c m n := h
      rcases hz with hz | hz | hz
      · rw [hz]
        exact ih m m (by simp)
      · rw [hz]
        intro hrn
        rcases best_ge hTrans m l with hr | hr
        · rw [hr] at hrn
          exact hnlt hrn
        · exact hnlt (tarjih_lt_trans hTrans hr hrn)
      · exact ih m z (by simp [hz])

/-- A preferred root gives its ruling with ẓannī force -/
theorem zann_of_preferred
    (hp : PreferredRootFor S le c a) :
    Zann S le c (S.ruling c.mas a) :=
  ⟨a, hp, rfl⟩

/-- If no preferred root has the ruling `h`, then `h` is not ẓannī -/
theorem not_zann_of
    (hNone : ∀ a, PreferredRootFor S le c a → S.ruling c.mas a ≠ h) :
    ¬ Zann S le c h := by
  rintro ⟨a, hpref, hrule⟩
  exact hNone a hpref hrule

end Qiyas
