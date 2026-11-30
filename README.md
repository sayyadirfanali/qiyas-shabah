# Qiyās al-Shabah

A formal model of *qiyās al-shabah* (inference by resemblance) in pure Lean 4, with no Mathlib.

The model follows Rahman, Oruç and Young, *Transference by Resemblance and Anchoring: Qiyās al-Shabah and the Fallacy of the Consequent* (preprint, 2026). Page numbers below refer to that paper.

## Design rules

- Witness-carrying structures are in `Type`, for example similarity (`Sim`) and the preferred root (`PreferredRootFor`).
- Relations are in `Prop`, for example the preorder, the ruling (`Hukm`) and counter-examples (`Naqd`).
- Do not use global `axiom`s. Each system is a model, given as a structure instance.
- `Zann` is an inductive judgment. It is not truth. A branch case receives a ruling only through `Zann`.

## What the paper says about transfer

Before a ruling (ḥukm) goes from a root case (aṣl) to a branch case (farʿ), the jurist must:

1. Fix the **carrier context** ⟨legal object, masʾala⟩.
2. **Rank** the rival root cases in that context.
3. **Transfer** the ruling in one direction only, from root to branch, with ẓannī (probable) force.

The paper also makes two claims about the dialogues (pp. 25–26):

1. The result must not change if the candidates are presented in a different order. See T5 and T17.
2. A transfer from one root without comparison is arbitrary. See T13.

## Sandbox

The "Slave" case is the main test case:

| Masʾala | Rivals | Naqḍ | Expected root |
|---|---|---|---|
| ownership | free person, beast | free person (the slave does not inherit) | beast |
| limb injury | free person, beast | none | free person (3 shared rulings against 2) |

Note: the ownership dialogue (p. 28) gives the counts as 2 and 2, but the quoted text (p. 15) says the free person has more resemblance. Set the counts deliberately and record why.

## Theorems

The theorems are listed in the order in which we will prove them. Related theorems are kept together.

**[core]** marks the first set of theorems to prove. **[stretch]** marks a later set.

### Group A: Selection

These theorems are about choosing the preferred root.

- **T1. Naqḍ Dominance** [core]
  A naqḍ-free similar rival defeats a root that has a naqḍ, whatever their counts are. (Type I.1, p. 15.)

- **T2. Subordinate Count**
  The count of shared rulings decides only among naqḍ-free candidates. (Type I.2, p. 17.)

- **T3. Non-Monotonicity**
  A new naqḍ or a new rival can remove a preferred root. Then the ẓannī conclusion is lost.

- **T4. Finite Existence (taqsīm)** [core]
  A preferred root exists when these conditions are true:
  - there is a finite list of candidates,
  - the ranking is decidable,
  - admissibility is decidable,
  - at least one candidate is admissible.

  The proof is constructive, so it is also the jurist's procedure. (Fn 23, p. 16.)

- **T5. Order Invariance (list)**
  The set of preferred roots does not change when the order of the candidate list changes. (p. 25.)

### Group B: Ẓann

These theorems are about the epistemic status of the conclusion.

- **T6. Ibn Taymiyya's Principle** [core]
  The form of the inference is certain. The probability comes from the premises. (Fn 14, p. 9.)
  - (a) Zann is closed under certain entailment: if `P → Q` and `Zann P`, then `Zann Q`.
  - (b) Zann is **not** closed under conjunction: `Zann P` and `Zann ¬P` do not give `Zann (P ∧ ¬P)`.

- **T7. Ikhtilāf (Non-Explosion)** [core]
  Two tied preferred roots can give contrary ẓannī verdicts with no contradiction. This follows from T6(b).

- **T8. No-Tie Uniqueness**
  If the ranking is strict and total on the admissible set, the preferred root is unique.
  T7 and T8 model the two positions in fn 47 (p. 34):
  - with ties, suspend judgment (T7);
  - a tie cannot occur (T8).

### Group C: The main thesis of the paper

These theorems test the claim that qiyās al-shabah is not the fallacy of the consequent.

- **T9. One Direction Only**
  No root case ever receives a ruling from a branch case. (p. 7.)

- **T10. Waṣfī vs Dhātī Transfer**
  The ruling may go only to a branch case that comes with a witnessed resemblance. That is the Σ-type `{x : B | Sim(aṣl, x)}`, the *waṣfī* reading. The ruling may not go to every element of the bare type `B`, the *dhātī* reading. The theorem has two parts:
  - (a) Transfer over the Σ-type is safe. Transfer over all of `B` is unsound in a model.
  - (b) From an element of the Σ-type you always get an element of `B`. From an element of `B` you cannot in general get back to the Σ-type, because the witness is missing.

  So an elimination step does not give a formation step. (Note 2, p. 2; p. 38.)

- **T11. Anti-Consequent Separation** [core]
  Define two transfer rules in the same honey/bile model:
  - the *fallacious rule*: a shared predicate (yellow) makes two subjects substitutable;
  - the *shabah rule*: a witnessed, ranked, one-directional transfer.

  The fallacious rule derives "bile is sweet" (the propagation on p. 4). The shabah rule does not.

- **T12. Carrier Context Necessity** [core]
  With the slave data, no similarity relation or ranking that ignores the masʾala can give both slave verdicts. So the carrier context must have two layers. (p. 14.)

- **T13. Arbitrariness without Comparison**
  Change the rule so that one resembling root is enough, with no ranking. Also assume that everything resembles everything ("there is no thing which does not resemble another thing", p. 26). Then every verdict becomes ẓannī, and the system is trivial. Comparison prevents this result.

### Group D: The dialogical line

These theorems are about the RevLog–DIAQS dialogues as a game. The moves are:
- claim,
- "How so?",
- supply witness,
- naqḍ,
- rival root,
- concede.

Strategies are trees.

- **T14. Termination and Determinacy**
  With finitely many candidates, every play is finite and one player has a winning strategy.

- **T15. Challenge Points**
  Each type of challenge corresponds to exactly one component of the package (x, r, h). The three types of challenge are to the witness, to the ranking and to the transfer. (p. 40.)

- **T16. Strategy–Proof Correspondence** [stretch]
  The Proponent has a winning strategy for `Zann (v x)` if and only if there is a term of the Σ-package (x, r, h). Prove this first for a small fragment: two candidates, and the I.1 and I.2 moves only.

- **T17. Order Invariance (game)**
  The winner does not change when the Enquirer presents the candidates in a different order. This is the dialogue version of T5.

## Open design decisions

Decide these before writing the skeleton:

1. Is naqḍ a **filter** (it removes a root), or the **first key** of a lexicographic order?
2. Does the ranking compare **roots**, or **(root, witness) pairs**?
3. Do the carrier types **depend on the masʾala**, or does an **empty `Sim`** mark an inadmissible pair?
4. Is `Naqd` a `Prop`, or a `Type` that names the counter-ruling?
5. For the game, do we use the **full immanent-reasoning apparatus** (play objects, the Socratic rule), or a **simple game** with only the DIAQS moves?