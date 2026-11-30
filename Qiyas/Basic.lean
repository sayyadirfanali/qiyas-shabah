namespace Qiyas

/-- Carrier context is a pair of branch case and Mas'ala -/
structure Context (Mas Far : Type) where
  far : Far
  mas : Mas

/-- Data about ruling, similarity, and counterexample from the sources -/
structure Shabah (Mas Asl Far Hukm : Type) where
  ruling  : Mas → Asl → Hukm             -- ruling of Root Case for that Mas'ala
  Similar : Context Mas Far → Asl → Prop -- similarity between Asl and Far given Mas'ala
  Naqd    : Context Mas Far → Asl → Prop -- counterexample given Mas'ala

/-- type alias of the weighing method to compare roots given carrier context -/
abbrev Tarjih (Mas Asl Far : Type) : Type :=
  Context Mas Far → Asl → Asl → Prop

variable {Mas Asl Far Hukm : Type}

/-- A root is admissible = it is similar given context and no counterexample exists -/
def Admissible (S : Shabah Mas Asl Far Hukm)
    (c : Context Mas Far) (a : Asl) : Prop :=
  S.Similar c a ∧ ¬ S.Naqd c a

/-- `<` relation which is defined given `≤` as: `a < b = a ≤ b ∧ ¬ b ≤ a` -/
def lt (le : Tarjih Mas Asl Far)
    (c : Context Mas Far) (a b : Asl) : Prop :=
  le c a b ∧ ¬ le c b a

/-- A root preferred = it is admissible and no other admissible root is higher (§3) -/
def PreferredRootFor (S : Shabah Mas Asl Far Hukm) (le : Tarjih Mas Asl Far)
    (c : Context Mas Far) (a : Asl) : Prop :=
  Admissible S c a ∧ ∀ b, Admissible S c b → ¬ lt le c a b

/-- ruling applies with Zanni force = exists some preferred root which has that ruling -/
def Zann (S : Shabah Mas Asl Far Hukm) (le : Tarjih Mas Asl Far)
    (c : Context Mas Far) (h : Hukm) : Prop :=
  ∃ a, PreferredRootFor S le c a ∧ S.ruling c.mas a = h

end Qiyas
