# SetModel

[![Lean Action CI](../../actions/workflows/lean_action_ci.yml/badge.svg)](../../actions/workflows/lean_action_ci.yml)

A Lean 4 library of set theory inside first-order models of ZF and ZFC, on Mathlib alone:

- definable predicates and functions, with tactics that prove definability, and notions that one
  formula defines in all models;
- ordinals, cardinals, elementary submodels, the constructible models `L(X)`, and the hereditarily
  ordinal definable sets;
- Woodin, supercompact, strongly compact and extendible cardinals;
- elementary embeddings of the universe and of its rank-initial segments, and Kunen's inconsistency;
- forcing: generic extensions, two-step iterations, quotients, the Levy collapse, Prikry forcing;
- stationary towers and their generic ultrapowers;
- universally Baire sets of reals;
- determinacy: from Woodin cardinals, and as an axiom;
- Suslin sets of reals under determinacy, and a reflection theorem for models `L(A, ℝ)`.

**Status.** Every result below is proved, and none takes a result of the literature as a hypothesis.
The library builds with no `sorry` and no axiom beyond Lean's standard [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice)
and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound); [`scripts/Audit.lean`](scripts/Audit.lean) checks this for every declaration and fails otherwise. AI
agents wrote the definitions and the proofs. No person has reviewed them.

**Not formalized.**

- the derived model theorem in general form: the library has the parts that its reflection theorem
  uses;
- the generalized continuum hypothesis in `L`, and fine structure;
- iterated forcing beyond two steps, proper forcing and forcing axioms.

## Setting

A universe is a type `V` with a structure for [`SetModel.L`](SetModel/SetTheory/Definability.lean#L33), the first-order language with one binary
relation. The classes `IsZF V` and `IsZFC V` say that `V` satisfies the axioms of ZF or of ZFC. The
relation need not be well-founded, so the theorems are not limited to transitive models.

- A set is an element of `V`, and the notation `x ∈ y`, `x ⊆ y` is the one of `V`.
- `DP P` and `DT f` say that a predicate and a function on `V` are definable with parameters. The
  tactic `prove_def` proves such goals. Separation and replacement apply to such predicates and
  functions.
- `UP P` and `UT f` say that one formula without parameters defines a notion in all models of ZF.
  The tactic `prove_up` proves such goals. They carry a notion to an inner model or to a forcing
  relation.
- An inner model `N` is a type, such as `classSub (InL X)` for `L(X)` or `HM P` for `HOD` with the
  parameter `P`. An embedding `EndEmb N V` relates it to `V`.
- Generic filters are taken over a countable model `V`. By [`models_of_countable`](SetModel/SetTheory/ModelsOfZFC.lean#L120), a sentence that holds
  in all countable models of ZFC is a consequence of ZFC, and by [`exists_countable_isZFC`](SetModel/SetTheory/ModelsOfZFC.lean#L112) there are
  countable models.

```lean
import SetModel
open SetModel

/-- The sets that are hereditarily ordinal definable from `P` are a model of ZFC. -/
example {V : Type} [L.Structure V] [IsZF V] (P : V) : IsZFC (HM P) := isZFC_HM P

/-- In a model of ZFC with arbitrarily large Woodin cardinals, the games with a universally Baire
payoff are determined. -/
example {V : Type} [L.Structure V] [IsZFC V] (h : ManyWoodin V) {A : V} (hA : IsUB A) (E : V) :
    IsDet omega E A := by
  obtain ⟨δ', -, h'⟩ := h ∅ isOrd_empty
  obtain ⟨δ, hδ, h⟩ := h δ' h'.1.1.1.1
  exact hA.isDet h.hasStrongEmb h'.hasStrongEmb hδ E
```

## Results

Names are in the namespace [`SetModel`](SetModel).

### Models and large cardinals

| Lean | Statement |
| --- | --- |
| [`isZF_inL`](SetModel/SetTheory/ConstructibleModel.lean#L193) | `L(X)` is a model of ZF |
| [`isZFC_HM`](SetModel/OrdinalDefinability/HOD.lean#L258) | the sets that are hereditarily ordinal definable from a parameter are a model of ZFC |
| [`exists_reflecting_extension`](SetModel/SetTheory/ReflectingExtension.lean#L174) | a countable model of ZFC has a countable elementary extension with a rank `V_Θ` that reflects all formulas |
| [`IsSupercompact.exists_reflection`](SetModel/SetTheory/Magidor.lean#L150) | Magidor's reflection of supercompactness |
| [`IsSupercompact.exists_isWoodin`](SetModel/SetTheory/WoodinLimit.lean#L70) | a supercompact cardinal is a limit of Woodin cardinals |
| [`IsWoodin.exists_strongEmb`](SetModel/SetTheory/WoodinEmbeddings.lean#L438) | the strong embeddings of a Woodin cardinal |

### Elementary embeddings

`V` is a model of ZFC. An embedding of the universe goes to a transitive class that is definable with
parameters.

| Lean | Statement |
| --- | --- |
| [`IsEmbedding.isZFC`](SetModel/Embeddings/ClassEmbeddings.lean#L60) | the target of an elementary embedding of the universe is a model of ZFC |
| `los`, [`isEmbedding_ultrapower`](SetModel/Embeddings/CompleteUltrapower.lean#L523) | Łoś's theorem and the elementary embedding for the ultrapower of the universe by an `ω₁`-complete ultrafilter |
| [`kunen_inconsistency`](SetModel/Embeddings/KunenInconsistency.lean#L136) | there is no nontrivial elementary embedding of `V_{α+2}` in itself (Kunen) |
| [`IsStationary.fodor`](SetModel/Embeddings/StationarySets.lean#L72) | Fodor's lemma |
| [`solovay_splitting`](SetModel/Embeddings/Splitting.lean#L188) | if an uncountable regular cardinal `κ` is a successor cardinal in `HOD_{Y}`, then `HOD_{Y}` has a partition of `κ ∩ cof(ω)` into `κ` many stationary sets (Solovay) |

### Forcing

| Lean | Statement |
| --- | --- |
| [`Generic.realize_iff`](SetModel/Forcing/Extension.lean#L137) | the truth lemma |
| [`Generic.isGenExt`](SetModel/Forcing/GenericExtension.lean#L154), [`IsGenExt.exists_equiv`](SetModel/Forcing/GenericExtension.lean#L176) | the generic extension is the least model of ZFC that contains `V` and `G`, and it is unique up to isomorphism over `V` |
| [`Generic.exists_iteration`](SetModel/Forcing/Iteration.lean#L281) | two-step iterations |
| [`Generic.exists_quotient`](SetModel/Forcing/Quotient.lean#L178) | if `V[G]` contains a generic filter `h`, then `G` is generic over `V[h]` |
| [`Generic.exists_absorb`](SetModel/Forcing/Absorption.lean#L173) | the Levy collapse absorbs small forcing notions |
| [`EndEmb.Caught.exists_symmetric_of`](SetModel/Forcing/SymmetricCollapse.lean#L119) | a model whose countable sequences of elements of `V` all come from small forcing has the same ones as some extension of `V` by the Levy collapse |
| [`Generic.hasStrongEmb_chk`](SetModel/Forcing/SmallForcing.lean#L417) | small forcing preserves Woodin cardinals, in the form of their strong embeddings |

### Stationary towers

| Lean | Statement |
| --- | --- |
| [`TowerUF.los`](SetModel/Ultrapower/Los.lean#L263) | Łoś's theorem for ultrapowers by tower ultrafilters |
| [`Generic.exists_isCollapse`](SetModel/StationaryTower/WellFounded.lean#L157) | the generic ultrapower by the countable tower at a Woodin cardinal is well-founded |
| [`Generic.IsCollapse.exists_eq_of_isFn`](SetModel/StationaryTower/OmegaClosed.lean#L154) | it is closed under countable sequences |
| [`Generic.exists_levyCol`](SetModel/StationaryTower/SymmetricExtension.lean#L44) | at a Woodin limit of Woodin cardinals, the countable tower and an extension by the Levy collapse have the same countable sequences of elements of `V` |

### Universally Baire sets

| Lean | Statement |
| --- | --- |
| [`isUB_iff_isCompl`](SetModel/UniversallyBaire/OfTrees.lean#L491) | the characterization by trees (Feng, Magidor and Woodin) |
| [`IsUB.chkEmb`](SetModel/UniversallyBaire/Preservation.lean#L53) | forcing that adds no reals preserves universally Baire sets |
| [`Generic.isUB_of_measures`](SetModel/UniversallyBaire/MartinSolovay.lean#L311) | countable systems of measures define universally Baire sets (Martin and Solovay) |
| [`IsUB.exists_closed`](SetModel/UniversallyBaire/RealQuantifiers.lean#L227) | closure under projections, from arbitrarily large Woodin cardinals |
| [`IsUB.exists_semiscale`](SetModel/UniversallyBaire/Semiscales.lean#L486) | universally Baire semiscales, from arbitrarily large Woodin cardinals |

### Determinacy from large cardinals

| Lean | Statement |
| --- | --- |
| [`IsHomSys.isDet`](SetModel/Determinacy/Games.lean#L310) | games on homogeneous sets are determined (Martin) |
| [`exists_homSys`](SetModel/Determinacy/MartinSteelInV.lean#L111) | the theorem of Martin and Steel on homogeneous trees |
| [`IsUB.isDet`](SetModel/Determinacy/HomogeneousUB.lean#L453) | games with a universally Baire payoff are determined, from two Woodin cardinals |
| [`IsUB.wadge`](SetModel/Determinacy/Wadge.lean#L356), [`IsUB.not_descending`](SetModel/Determinacy/WadgeOrder.lean#L187) | the Wadge lemma and the theorem of Martin and Monk for universally Baire sets |
| [`InL.ad`](SetModel/Suslin/LargerModel.lean#L209) | `L(A, ℝ)` satisfies the axiom of determinacy if its sets of reals are universally Baire and there are arbitrarily large Woodin cardinals |

### The axiom of determinacy

The universe is a model of ZF. Some of the theorems also assume a form of dependent choice, which
their statements show.

| Lean | Statement |
| --- | --- |
| [`Cn.dich`](SetModel/Determinacy/ConeMeasure.lean#L343), [`Cn.all`](SetModel/Determinacy/ConeMeasure.lean#L329) | the cone measure (Martin) |
| [`exists_code_of_cdet`](SetModel/Determinacy/CodingLemma.lean#L339) | the coding lemma (Moschovakis) |
| [`AD.exists_gen`](SetModel/Determinacy/KunenMeasures.lean#L337) | every ultrafilter on an ordinal below `Θ` is generated by a function on the degrees (Kunen) |
| [`AD.exists_isPC`](SetModel/Determinacy/ExistsPartitionCardinals.lean#L365) | partition cardinals are cofinal in `Θ` (Kechris, Kleinberg, Moschovakis and Woodin) |
| [`AD.isWadgeWo`](SetModel/Determinacy/WadgeDeterminacy.lean#L388) | the Wadge order is a prewellorder |
| [`dc_of_inL`](SetModel/Determinacy/DependentChoice.lean#L241) | dependent choice for the reals gives dependent choice in `L(C, ℝ)` |
| [`AD.exists_sys_of_tree`](SetModel/Determinacy/WeakHomogeneity.lean#L939) | trees on `ω × κ` are weakly homogeneous, for an infinite `κ < Θ` such that the ultrafilters on its finite sequences are an image of the reals |
| [`AD.cone_woodin`](SetModel/HODWoodin/ConeWoodin.lean#L193) | for a cone of degrees, the cardinal successor of the reals of the model of a degree is a Woodin cardinal in a model of hereditarily ordinal definable sets (Koellner and Woodin) |
| [`AD.exists_woodinModel`](SetModel/HODWoodin/WoodinModel.lean#L434) | a Prikry extension has an inner model of ZFC with infinitely many Woodin cardinals below `ω₁` of `V` |
| [`WoodinModel.exists_symmetric`](SetModel/Reflection/SymmetricExtension.lean#L259) | the reals of `V` are the reals of a symmetric collapse of that model |

### Suslin sets and reflection

| Lean | Statement |
| --- | --- |
| [`AD.isSemiscale_pnm`](SetModel/Suslin/SecondPeriodicity.lean#L428) | second periodicity for semiscales (Moschovakis) |
| [`AD.ordinal_det`](SetModel/Suslin/OrdinalDeterminacy.lean#L617) | ordinal determinacy for Suslin and co-Suslin payoffs |
| [`AD.bigU_mem`](SetModel/Suslin/WellorderedUnions.lean#L47) | closure of pointclasses under well-ordered unions |
| [`AD.nonempty_suslinTop`](SetModel/Suslin/LargestSuslin.lean#L1198) | the largest class of Suslin sets, for a model of determinacy with a set of reals that is not Suslin, inside a larger model in which all its sets of reals are Suslin |
| [`SuslinTop.exists_isGT`](SetModel/Suslin/GoodTree.lean#L396) | a good tree on the largest Suslin cardinal |
| [`hullStatement`](SetModel/Reflection/Main.lean#L457) | the hull theorem: no counterexample to reflection over a symmetric extension |
| [`reflectsGood_SCS`](SetModel/Reflection/Setting.lean#L562) | let `V` be countable with arbitrarily large inaccessible cardinals, and let `L(A, ℝ)` satisfy determinacy and have a good tree on its largest Suslin cardinal: a real formula that holds there for some set of reals holds for a set that is Suslin with its complement |

## Method

The module docstrings describe each argument, name its source and record where it departs from that
source.

- **Definability.** A predicate is definable when a formula of Mathlib's first-order logic defines
  it. The tactics follow the syntax of the predicate, so separation, replacement and recursion apply
  to functions that are written in the usual notation. For notions with one formula in all models,
  a theorem on all models applies to `V`, to its inner models and to its generic extensions.
- **Forcing.** The forcing relation is defined in `V` by recursion on formulas, and names are
  evaluated at a generic filter by recursion on their rank. The model `V` is countable and need not
  be well-founded.
- **Stationary towers.** The ultrapower consists of the functions of `V` with domain in the generic
  filter. At a Woodin cardinal, countable sets that capture predense sets are stationary; this gives
  its well-foundedness and its closure under countable sequences.
- **Universally Baire sets.** A set of reals is universally Baire if and only if trees complement it
  in all generic extensions. From Woodin cardinals such a set is given by a countable system of
  measures, and the trees of Martin and Solovay go from the measures back to the property.
- **Determinacy from Woodin cardinals.** The measures of a universally Baire set satisfy the
  hypotheses of the theorem of Martin and Steel, which gives a homogeneous tree for the complement;
  a game on a homogeneous set is determined by Martin's argument.
- **The axiom of determinacy.** Strategies are functions with codes in the reals. The coding lemma
  is proved for an abstract family of predicates, with the determinacy of one game as a hypothesis,
  and its versions are instances. The measures of Kunen's theorem come from the cone measure.
- **Woodin cardinals in inner models.** On a cone, the reflection function and the extender it
  generates show that the successor of the reals of a degree is a Woodin cardinal in a model of
  ordinal definable sets. A Prikry forcing with degrees joins infinitely many of these models, and
  Vopěnka's forcing makes each real of `V` generic over the result.
- **Reflection.** Infinitary codes give the largest class of Suslin sets, and a fixed point of the
  recursion theorem gives this class a good tree. A counterexample to reflection passes to a model
  with Woodin cardinals, where two elementary submodels, one inside the other, contradict each
  other.

### Sources

The last column says how the proofs here depart from the source.

| Source | Read | Used for | Departures |
| --- | --- | --- | --- |
| Neeman (2010) | Sections 1 to 3 and 5 | extenders and their ultrapowers, types, the theorem of Martin and Steel | the measures form a system of any kind, not only the one of a tree; the model may be ill-founded |
| Koellner, Woodin (2010) | Sections 2 to 7 | the coding lemma, Kunen's theorem, Woodin cardinals in models of ordinal definable sets, the Prikry forcing with degrees, Vopěnka's forcing | the ultrafilters are countably complete by a game on flip sets, without Lebesgue measurability; one coding lemma covers the separate proofs of the source; the universal sets are constructed |
| Steel (2009), in the version of 2008 | Sections 1, 2, 4, 6 and 7 | homogeneous trees, tree production, weak homogeneity under determinacy, the reflection argument | the reflection theorem concerns one model `L(A, ℝ)` with a good tree; the ultrapower by the cone measure and its well-foundedness are written out |
| Larson (2023) | Chapters 2 to 9, 11 and 13 | partition cardinals, ordinal determinacy, infinitary codes, pointed trees, weak homogeneity | the codes are bounded below the cardinal, and not only of small size; well-ordered unions need the length of a prewellorder in the class |
| Larson (2012) | the notes | the restriction of the countable tower to smaller towers, the symmetric collapse | the capturing lemma comes from the generic embedding, not from a chain of countable models |
| Goldberg, Hathaway (2025) | Section 9 | homogeneous trees in `HOD`, the basis property | the levels are those over a closed family of sets of reals |
| Wilson (2012) | Chapter 3 | types over a tree, the semiscale on the complement of a projection, the comparison of models of determinacy | the determinacy is proved for the types only |
| Ketchersid (2011) | Section 3 | functions on pointed trees | |

Cited for a statement or its origin, and not read: Devlin (1984), Feng, Magidor and Woodin (1992),
Jech (2003), Kanamori (2003), Kechris (1978, 1981, 1995), Kechris, Kleinberg, Moschovakis and Woodin
(1981), the volume of Kechris, Löwe and Steel (2008), Kechris and Moschovakis (1978), Kechris and
Woodin (1983), Kunen (1980), Magidor (1971), Martin (1968, 1970), Martin and Solovay (1969), Martin
and Steel (1989, 2008), Moschovakis (1981, 2009), Myhill and Scott (1971), Prikry (1970), Scott
(1961), Solovay (1978), Van Wesep (1978), Vopěnka and Hájek (1972), Wadge (1983), Woodin (2010).
Full references are in [docs/REFERENCES.md](docs/REFERENCES.md).

## Literature

| Result | Origin | Later work |
| --- | --- | --- |
| No elementary embedding of `V_{α+2}` in itself | Kunen 1971 | |
| Games on homogeneous sets, the cone measure | Martin 1968, 1970 | |
| Universally Baire sets from systems of measures | Martin and Solovay 1969 | Feng, Magidor and Woodin 1992: the universally Baire sets and their characterization by trees |
| Homogeneous trees below a Woodin cardinal | Martin and Steel 1989 | Neeman 2010: an exposition by iterated ultrapowers |
| The Wadge order | Wadge 1983; Martin and Monk, in Van Wesep 1978 | |
| Partition cardinals cofinal in `Θ` | Kechris, Kleinberg, Moschovakis and Woodin 1981 | Kechris and Woodin 1983: the equivalence with determinacy |
| Woodin cardinals from determinacy | Woodin, in Koellner and Woodin 2010 | |
| The derived model theorem and the reflection to Suslin and co-Suslin sets | Woodin, in Steel 2009 | Goldberg and Hathaway 2025: absoluteness between `V` and `HOD` |

### Related formalizations

Searched on 2026-12-26: GitHub code search and the web. Third-party code was read as text; none of
it was built or audited. The projects are in Lean 4 unless said otherwise. Forcing and the
determinacy of Borel games are formalized in several of them. Outside of
[lean4-ultimate-l](https://github.com/vltanh/lean4-ultimate-l), the source of this library, and the
project based on it, no formalization of the stationary tower, of universally Baire sets, or of
consequences of the axiom of determinacy was found.

| Project | Overlap | Not seen there |
| --- | --- | --- |
| [xccElephant/zfc-forcing-lean](https://github.com/xccElephant/zfc-forcing-lean) | first-order ZFC, `L`, forcing over countable models, Prikry forcing, the Levy collapse, measurable cardinals | Woodin cardinals; determinacy |
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), `PaperLib/SetTheory` | generic extensions of transitive models, iterated proper forcing; the determinacy of analytic games from a measurable cardinal; premice | stationary towers; determinacy from Woodin cardinals |
| [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti), `TauCeti/SetTheory` | the axioms of ZFC as sentences, names and generic extensions; measurable cardinals | Woodin cardinals; determinacy |
| [sven-manthe/A-formalization-of-Borel-determinacy-in-Lean](https://github.com/sven-manthe/A-formalization-of-Borel-determinacy-in-Lean) | Gale–Stewart games, the determinacy of Borel games | games with a payoff beyond the Borel sets |
| [ap-in-indy/lean-ultimate-l-measures](https://github.com/ap-in-indy/lean-ultimate-l-measures) | small forcing and lifts of measures, universally Baire sets from presentations by measures; it builds on a commit of [lean4-ultimate-l](https://github.com/vltanh/lean4-ultimate-l) | consequences of the axiom of determinacy |
| [flypitch](https://github.com/flypitch/flypitch), Lean 3 | forcing by Boolean-valued models, the independence of the continuum hypothesis | large cardinals; determinacy |
| Isabelle/ZF ([Gunther, Pagano, Sánchez Terraf and Steinberg](https://arxiv.org/abs/2210.15609)) | forcing over countable transitive models, the independence of the continuum hypothesis | large cardinals; determinacy |

## Using the library

Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1`, the module system. In a [`lakefile.toml`](lakefile.toml), with `<commit>`
replaced by the full hash of the commit to use:

```toml
[[require]]
name = "SetModel"
git = "https://github.com/vltanh/lean4-set-model"
rev = "<commit>"
```

Then `import SetModel`, or one of its modules. Build with `lake build`; audit the axioms with
`lake env lean scripts/Audit.lean` (it fails if a declaration of the library depends on `sorry` or
on any axiom beyond [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound)). The links of the documents to
the code are checked with `python3 scripts/linkify_docs.py --check`.

| Directory | Contents |
| --- | --- |
| [`SetModel/SetTheory/`](SetModel/SetTheory) | the axioms, definability, ordinals and cardinals, `L(X)`, elementary submodels, large cardinals |
| [`SetModel/Embeddings/`](SetModel/Embeddings) | cofinality and stationary sets, cardinals of inner models, elementary embeddings of the universe, of rank-initial segments and with a predicate, strongly compact cardinals |
| [`SetModel/Forcing/`](SetModel/Forcing) | forcing |
| [`SetModel/Ultrapower/`](SetModel/Ultrapower), [`SetModel/StationaryTower/`](SetModel/StationaryTower) | tower ultrafilters and stationary towers |
| [`SetModel/UniversallyBaire/`](SetModel/UniversallyBaire) | universally Baire sets, trees and systems of measures |
| [`SetModel/Determinacy/`](SetModel/Determinacy) | games, the theorem of Martin and Steel, and consequences of the axiom of determinacy |
| [`SetModel/OrdinalDefinability/`](SetModel/OrdinalDefinability), [`SetModel/HODWoodin/`](SetModel/HODWoodin) | ordinal definability, and Woodin cardinals in models of ordinal definable sets |
| [`SetModel/Suslin/`](SetModel/Suslin), [`SetModel/Reflection/`](SetModel/Reflection) | Suslin sets under determinacy, and the reflection theorem |
| [`scripts/`](scripts) | the audit and the tools for this document |

## Credits

- Maintained by The-Anh Vu-Le.
- Written by Claude (Opus 5.6, model `claude-opus-5-6`) in Claude Code, as the set theory for the
  formalization of A. Poveda, *The failure of the Ultimate-L conjecture*
  ([arXiv:2612.36019](https://arxiv.org/abs/2612.36019)), in
  [lean4-ultimate-l](https://github.com/vltanh/lean4-ultimate-l). That repository has the paper's
  own results.
- No person has reviewed the statements or the proofs; Lean has checked the proofs.

## Licence

Apache 2.0 ([`LICENSE`](LICENSE)).
