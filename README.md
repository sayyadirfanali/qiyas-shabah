# Qiyās al-Shabah in Lean 4

A small, constructive Lean 4 prototype modelling *Qiyās al-Shabah* (correlational inference by resemblance), based on Shahid Rahman, Rahmi Oruç, and Walter Edward Young, *Transference by Resemblance and Anchoring: Qiyās al-Shabah and the Fallacy of the Consequent* (preprint, 2026).

It formalises the core comparative framework, proves several of the paper's meta-claims (including the contrast with Aristotle's fallacy of the consequent), and checks the juristic and rational cases studied in the paper.

It also includes a small proof-carrying query interface and an experimental local-LLM frontend.

The project uses core Lean 4 with **no Mathlib**.

No theorem depends on `Classical.choice` (which implies the Law of Excluded Middle), so the proofs are constructive.
This was checked with `#print axioms`. Only the code that turns records into text uses Lean's standard library, which depends on it.

---

## The Model

The main idea of *Qiyās al-Shabah* is that a ruling (*Ḥukm*) is transferred from a root-case (*Aṣl*) to a branch-case (*Farʿ*) only within a carrier context.

I denote the **Carrier Context** as a structure which is isomorphic to the ordered pair `⟨far, mas⟩` which contains the legal object (*Farʿ*) and the *Masʾala*.

[`Qiyas/Basic.lean`](Qiyas/Basic.lean) (simplified):

```lean
structure Context (Mas Far : Type) where
  far : Far
  mas : Mas
```

I also devise a type `Shabah` to store the data from the sources including the ruling (a function of *Masʾala* and *Aṣl*), and the similarity and *Naqḍ* predicates (which return `Prop`).

```lean
structure Shabah (Mas Asl Far Hukm : Type) where
  ruling  : Mas → Asl → Hukm
  Similar : Context Mas Far → Asl → Prop
  Naqd    : Context Mas Far → Asl → Prop
```

To be able to compare the root cases, I also define a simple relation type called `Tarjih`, values of which I later use as an ordering (with a transitivity hypothesis where a theorem needs it).

```lean
abbrev Tarjih (Mas Asl Far : Type) : Type :=
  Context Mas Far → Asl → Asl → Prop

def lt le c a b := le c a b ∧ ¬ le c b a
```

`le c a b` means that in context `c`, root `b` is at least as preferable as root `a` (roughly, `a ≤ b`).

I then define a few relevant predicates like admissibility and preference on *Aṣl* and also define `Zann` for *Ḥukm*.

1. An *Aṣl* is **admissible** if it is similar to the branch in that carrier context and free of *Naqḍ* (counter-example).
2. An *Aṣl* is **preferred** if it is admissible and no other admissible root strictly outranks it under the comparative weighing (*tarjīḥ*).
3. A *Ḥukm* holds with ***Ẓannī* force** if some preferred root carries that ruling.

```lean
def Admissible S c a := S.Similar c a ∧ ¬ S.Naqd c a

def PreferredRootFor S le c a :=
  Admissible S c a ∧ ∀ b, Admissible S c b → ¬ lt le c a b

def Zann S le c h := ∃ a, PreferredRootFor S le c a ∧ S.ruling c.mas a = h
```

Each specific case under the examples of *Qiyās al-taḥqīq* and *Qiyās al-taqrīb* shares this single structure but supplies its own `Shabah` data and its own `Tarjih` ordering.

**A note on `Prop` vs `Type`:**
In Lean, `Prop` is proof-irrelevant, while only `Type` preserves computational content and witnesses.

[`Qiyas/Basic.lean`](Qiyas/Basic.lean) keeps `Similar`, `Naqd`, `PreferredRootFor`, and `Zann` in `Prop` so that the general meta-theorems stay clean.

So that the dialogue can name the chosen root, the Proponent's package `(x, r, h)` from Section 3 of the paper is lifted into `Type` as the structure `Justification` which explicitly carries the chosen *Aṣl* root, the admissibility proof, the maximality proof, and the ruling transfer.

[`Qiyas/Dialogue.lean`](Qiyas/Dialogue.lean)
```lean
structure Justification (S : Shabah Mas Asl Far Hukm) (le : Tarjih Mas Asl Far)
    (c : Context Mas Far) (h : Hukm) where
  root     : Asl
  howSo    : Admissible S c root
  noRival  : ∀ b, Admissible S c b → ¬ lt le c root b
  transfer : S.ruling c.mas root = h
```

---

## Theorems

[`Qiyas/Claims.lean`](Qiyas/Claims.lean) adds two more definitions:

1. `IgnoresMas`: A system "ignores the *Masʾala*" if Similarity, *Naqḍ* and Weighing give the same answer when only the *Masʾala* changes. The branch and the roots stay the same and they still decide everything:

```lean
structure IgnoresMas S le : Prop where
  similar : ∀ x m1 m2 a,   S.Similar ⟨x, m1⟩ a ↔ S.Similar ⟨x, m2⟩ a
  naqd    : ∀ x m1 m2 a,   S.Naqd ⟨x, m1⟩ a ↔ S.Naqd ⟨x, m2⟩ a
  tarjih  : ∀ x m1 m2 a b, le ⟨x, m1⟩ a b ↔ le ⟨x, m2⟩ a b
```

2. `ArbitraryZann`: A ruling holds without comparison (arbitrary) if there exists an admissible root which has that ruling:

```lean
def ArbitraryZann S c h := ∃ a, Admissible S c a ∧ S.ruling c.mas a = h
```

### General Claims ([`Qiyas/Claims.lean`](Qiyas/Claims.lean))

| Theme | Claim | Theorem |
|---|---|---|
| Selection 1 (*Naqḍ* Dominance) | A root with a *Naqḍ* is never preferred, regardless of the weighing method (Type I.1) | `naqd_dominance` |
| Selection 2 (*Taqsīm*) | Given a finite, non-empty list of admissible roots and a transitive weighing method, a preferred root exists (fn. 23) | `exists_preferred` |
| Selection 3 (Uniqueness) | If every pair of distinct admissible roots is strictly ordered, the preferred root is unique (fn. 47) | `preferred_unique` |
| Carrier Context Relevance | If a system ignores the *Masʾala*, any root preferred in one *Masʾala* is preferred in every *Masʾala* | `preferred_transfer` |
| *Ẓann* (Ibn Taymiyya's reading) | Given a preferred root, the transfer of its ruling is certain, and the Slave theorems show that *Ẓann* enters only through the premises (fn. 14) | `transfer_is_certain` |
| Comparison | Every *Ẓannī* ruling is also an arbitrary ruling, i.e. one reached without comparison (*Tarjīḥ* only filters out arbitrary transfers) | `arbitrary_of_zann` |

### Case-Level Claims

| Claim | Theorem |
|---|---|
| The fallacious rule yields "bile is sweet" but the *Shabah* rule blocks it | `Bile.fallacy_bile_sweet`, `Bile.*.bile_not_sweet` |
| Three independent mechanisms each block "bile is sweet": Relevance, *Naqḍ*, and Weighing | `Bile.Relevance`, `Bile.NaqdCase`, `Bile.Weighing` |
| "bile is sweet" follows without comparison but with *Tarjīḥ*, it is blocked | `Bile.Weighing.comparison_blocks_sweet` |
| No system that *ignores the Masʾala* can yield both slave verdicts | `Slave.carrier_context_necessary` |
| Changing the *Naqḍ* or the weighing method changes the *Ẓannī* verdict | `Slave.naqd_changes_zann`, `Slave.weighing_changes_zann` |
| In a tie, two distinct rulings can both be *Ẓannī* without contradiction (§3, contrast fn. 47) | `Witness.tie_both_zann` |

---

## Cases Formalised ([`Qiyas/Cases/`](Qiyas/Cases/))

For each context, the file proves the *Ẓannī* ruling, and also proves that the rival ruling is *NOT Ẓannī*. It also builds a type-checked `CaseDialogue` recording the Proponent's justification and the reason each rival root is blocked.

| Case | File | Type | Decisive factor |
|---|---|---|---|
| Slave, ownership | [`Slave.lean`](Qiyas/Cases/Slave.lean) | I.1 (*naqḍ*) | Free person has a *naqḍ* (inheritance) |
| Slave, limb injury | [`Slave.lean`](Qiyas/Cases/Slave.lean) | I.2 (count) | 3 shared indicator rulings vs. 2 |
| Scammony | [`Scammony.lean`](Qiyas/Cases/Scammony.lean) | I.3 (predominant attribute) | Attribute carrying more rulings (ingestion) |
| Witness | [`Witness.lean`](Qiyas/Cases/Witness.lean) | II.1 (predominance) | Predominance of obedience vs. disobedience |
| Rosewater | [`Rosewater.lean`](Qiyas/Cases/Rosewater.lean) | II.1 (predominance) | Predominance of water vs. rosewater |
| Black & white mixture | [`Colour.lean`](Qiyas/Cases/Colour.lean) | II.1 (predominance) | Predominance of black vs. white |
| Green | [`Colour.lean`](Qiyas/Cases/Colour.lean) | II.2 (proximity) | Closer to black on lightness scale |
| Ostrich | [`Ostrich.lean`](Qiyas/Cases/Ostrich.lean) | II.2 (proximity) | Closer resemblance to camel than cow |
| *Ṭahāra* | [`Tahara.lean`](Qiyas/Cases/Tahara.lean) | II.3 (genus) | Shared genus (*Mujānasa*) |
| Honey & bile | [`Bile.lean`](Qiyas/Cases/Bile.lean) | Fallacy of the consequent | Blocked by relevance, *Naqḍ*, or weighing (adds Aloe & "not a food") |

Some data is mine, not the paper's: the scammony weights (2 and 1), the example amounts (witness, rosewater, black & white), the lightness scale for green, the ostrich's shared properties, the *Ṭahāra* names, and in the bile case, aloe and "not a food".

---

## Proof-Carrying Query Interface & AI Frontend

[`Qiyas/Dialogue.lean`](Qiyas/Dialogue.lean) packages each case into two proof-carrying structures:

- `Justification`: the Proponent's package which helps answer the three challenges of §3 (similarity witness, comparative ranking, and ruling transfer).
- `Blocked`: the Respondent's refutation of a rival root, whose reason (`inadmissible`, `naqd`, or `rival`) is fixed by the Lean proof that constructs it.

A small compile-time macro (`citation%`) checks that every cited theorem exists and copies its exact type signature into the record.
The dialogue layer therefore cannot state a verdict or cite a theorem that Lean has not verified (the question and fact texts are written by hand).

The executable `qiyas` ([`Main.lean`](Main.lean), [`Qiyas/Interface.lean`](Qiyas/Interface.lean)) accepts JSON queries (`whichRoot`, `howSo`, `whyRuling`, `whyNot`, `claim`) and returns verified answers with their Lean citations.

### The Neuro-Symbolic Split ([`frontend/ask.py`](frontend/ask.py))

[`frontend/ask.py`](frontend/ask.py) puts a local language model (via Ollama) in front of `qiyas` so you can ask questions in plain English. The boundary is strict:

1. **The LLM only translates** the English question into a structured JSON `Query` (validated against the known cases and roots). It never generates rulings, reasons, or citations.
2. **Lean is the sole oracle**, answering from checked `CaseDialogue` records.
3. **Fixed Python templates** render Lean's JSON response and its compile-time-verified theorem statements back into English.

Example session (implicit arguments omitted from the statements):

```text
> Why can't the slave follow the free person in ownership?
  Parsed as: {"id": "slave.ownership", "challenge": "whyNot", "root": "free person"}
The free person is not the root, because it has a naqḍ (a counter-example from the sources).
  Proved in Lean:
    Qiyas.Slave.freePerson_has_naqd_ownership
      : s.Naqd { far := Branch.slave, mas := Mas.ownership } Root.freePerson
    Qiyas.naqd_dominance
      : S.Naqd c a → ¬PreferredRootFor S le c a
```

---

## Current Limitations

- **No stateful game layer yet:** `ask.py` is currently a single-turn, stateless query interface over pre-proved dialogues. It serves as a precursor rather than a full dialogical logic implementation. Adding turn-taking, role-switching (e.g., in the limb-injury dialogue), plays, and winning strategies is a natural next step.
- **No *Dhātī* vs. *Waṣfī* distinction in the type layer:** Every transfer in this model is *Waṣfī* (anchored to a carrier context). The *Dhātī* bearer function $f_B^d$ is not modelled separately.
- ***Naqḍ* is given as data:** Each case supplies `Naqd` directly rather than deriving it from a formalised corpus of Qurʾān/Sunna/fiqh rules.
- **Direct case proofs:** The individual cases prove their preferred roots directly rather than invoking `exists_preferred` or `preferred_unique`.

---

## Build and Run

```bash
lake build
lake exe qiyas --cases            # print all verified dialogue records as JSON

# Optional: run the local-LLM English frontend
ollama pull qwen2.5:7b-instruct
python3 frontend/ask.py
```

## Authorship

I designed the model, definitions, and semantics. I also wrote some core proofs and reviewed every theorem statement. Claude and Gemini assisted with the instance proofs and the code for the dialogue layer. Every proof is checked by the Lean kernel.

## Contact

Irfan Ali | irfanali.org
