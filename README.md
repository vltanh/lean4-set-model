# SetModel

[![Lean Action CI](../../actions/workflows/lean_action_ci.yml/badge.svg)](../../actions/workflows/lean_action_ci.yml)

A Lean 4 library of set theory inside first-order models of ZF and ZFC, on Mathlib alone:

- definable predicates and functions, with tactics that prove definability, and notions that one
  formula defines in all models;
- ordinals, cardinals, elementary submodels, the constructible models `L(X)`, and the hereditarily
  ordinal definable sets;
- Woodin, supercompact and extendible cardinals;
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
- `UP P` and `UT f` say that one formula without parameters defines a notion in all models of ZF. The
  tactic `prove_up` proves such goals. They carry a notion to an inner model or to a forcing relation.
- An inner model `N` is a type, such as `classSub (InL X)` for `L(X)` or `HM P` for `HOD` with the
  parameter `P`. An embedding `EndEmb N V` relates it to `V`.
- Generic filters are taken over a countable model `V`. By [`models_of_countable`](SetModel/SetTheory/ModelsOfZFC.lean#L108), a sentence that holds
  in all countable models of ZFC is a consequence of ZFC, and by [`exists_countable_isZFC`](SetModel/SetTheory/ModelsOfZFC.lean#L101) there are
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

Names are in the namespace [`SetModel`](SetModel). The docstring of each module cites its sources.

### Models and large cardinals

| Lean | Statement |
| --- | --- |
| [`isZF_inL`](SetModel/SetTheory/ConstructibleModel.lean#L151) | `L(X)` is a model of ZF |
| [`isZFC_HM`](SetModel/OrdinalDefinability/HOD.lean#L218) | the sets that are hereditarily ordinal definable from a parameter are a model of ZFC |
| [`exists_reflecting_extension`](SetModel/SetTheory/ReflectingExtension.lean#L168) | a countable model of ZFC has a countable elementary extension with a rank `V_Θ` that reflects all formulas |
| [`IsSupercompact.exists_reflection`](SetModel/SetTheory/Magidor.lean#L142) | Magidor's reflection of supercompactness |
| [`IsSupercompact.exists_isWoodin`](SetModel/SetTheory/WoodinLimit.lean#L66) | a supercompact cardinal is a limit of Woodin cardinals |
| [`IsWoodin.exists_strongEmb`](SetModel/SetTheory/WoodinEmbeddings.lean#L370) | the strong embeddings of a Woodin cardinal |

### Forcing

| Lean | Statement |
| --- | --- |
| [`Generic.realize_iff`](SetModel/Forcing/Extension.lean#L137) | the truth lemma |
| [`Generic.isGenExt`](SetModel/Forcing/GenericExtension.lean#L144), [`IsGenExt.exists_equiv`](SetModel/Forcing/GenericExtension.lean#L164) | the generic extension is the least model of ZFC that contains `V` and `G`, and it is unique up to isomorphism over `V` |
| [`Generic.exists_iteration`](SetModel/Forcing/Iteration.lean#L251) | two-step iterations |
| [`Generic.exists_quotient`](SetModel/Forcing/Quotient.lean#L147) | if `V[G]` contains a generic filter `h`, then `G` is generic over `V[h]` |
| [`Generic.exists_absorb`](SetModel/Forcing/Absorption.lean#L140) | the Levy collapse absorbs small forcing notions |
| [`EndEmb.Caught.exists_symmetric_of`](SetModel/Forcing/SymmetricCollapse.lean#L94) | a model whose countable sequences of elements of `V` all come from small forcing has the same ones as some extension of `V` by the Levy collapse |
| [`Generic.hasStrongEmb_chk`](SetModel/Forcing/SmallForcing.lean#L374) | small forcing preserves Woodin cardinals, in the form of their strong embeddings |

### Stationary towers

| Lean | Statement |
| --- | --- |
| [`TowerUF.los`](SetModel/Ultrapower/Los.lean#L259) | Łoś's theorem for ultrapowers by tower ultrafilters |
| [`Generic.exists_isCollapse`](SetModel/StationaryTower/WellFounded.lean#L136) | the generic ultrapower by the countable tower at a Woodin cardinal is well-founded |
| [`Generic.IsCollapse.exists_eq_of_isFn`](SetModel/StationaryTower/OmegaClosed.lean#L128) | it is closed under countable sequences |
| [`Generic.exists_levyCol`](SetModel/StationaryTower/SymmetricExtension.lean#L37) | at a Woodin limit of Woodin cardinals, the countable tower and an extension by the Levy collapse have the same countable sequences of elements of `V` |

### Universally Baire sets

| Lean | Statement |
| --- | --- |
| [`isUB_iff_isCompl`](SetModel/UniversallyBaire/OfTrees.lean#L438) | the characterization by trees (Feng, Magidor and Woodin) |
| [`IsUB.chkEmb`](SetModel/UniversallyBaire/Preservation.lean#L49) | forcing that adds no reals preserves universally Baire sets |
| [`Generic.isUB_of_measures`](SetModel/UniversallyBaire/MartinSolovay.lean#L241) | countable systems of measures define universally Baire sets (Martin and Solovay) |
| [`IsUB.exists_closed`](SetModel/UniversallyBaire/RealQuantifiers.lean#L180) | closure under projections, from arbitrarily large Woodin cardinals |
| [`IsUB.exists_semiscale`](SetModel/UniversallyBaire/Semiscales.lean#L374) | universally Baire semiscales, from arbitrarily large Woodin cardinals |

### Determinacy from large cardinals

| Lean | Statement |
| --- | --- |
| [`IsHomSys.isDet`](SetModel/Determinacy/Games.lean#L244) | games on homogeneous sets are determined (Martin) |
| [`exists_homSys`](SetModel/Determinacy/MartinSteelInV.lean#L94) | the theorem of Martin and Steel on homogeneous trees |
| [`IsUB.isDet`](SetModel/Determinacy/HomogeneousUB.lean#L367) | games with a universally Baire payoff are determined, from two Woodin cardinals |
| [`IsUB.wadge`](SetModel/Determinacy/Wadge.lean#L283), [`IsUB.not_descending`](SetModel/Determinacy/WadgeOrder.lean#L138) | the Wadge lemma and the theorem of Martin and Monk for universally Baire sets |
| [`InL.ad`](SetModel/Suslin/LargerModel.lean#L168) | `L(A, ℝ)` satisfies the axiom of determinacy if its sets of reals are universally Baire and there are arbitrarily large Woodin cardinals |

### The axiom of determinacy

The universe is a model of ZF. Some of the theorems also assume a form of dependent choice, which
their statements show.

| Lean | Statement |
| --- | --- |
| [`Cn.dich`](SetModel/Determinacy/ConeMeasure.lean#L291), [`Cn.all`](SetModel/Determinacy/ConeMeasure.lean#L281) | the cone measure (Martin) |
| [`exists_code_of_cdet`](SetModel/Determinacy/CodingLemma.lean#L286) | the coding lemma (Moschovakis) |
| [`AD.exists_gen`](SetModel/Determinacy/KunenMeasures.lean#L260) | every ultrafilter on an ordinal below `Θ` is generated by a function on the degrees (Kunen) |
| [`AD.exists_isPC`](SetModel/Determinacy/ExistsPartitionCardinals.lean#L303) | partition cardinals are cofinal in `Θ` (Kechris, Kleinberg, Moschovakis and Woodin) |
| [`AD.isWadgeWo`](SetModel/Determinacy/WadgeDeterminacy.lean#L297) | the Wadge order is a prewellorder |
| [`dc_of_inL`](SetModel/Determinacy/DependentChoice.lean#L191) | dependent choice for the reals gives dependent choice in `L(C, ℝ)` |
| [`AD.exists_sys_of_tree`](SetModel/Determinacy/WeakHomogeneity.lean#L716) | trees on `ω × κ` are weakly homogeneous, for an infinite `κ < Θ` such that the ultrafilters on its finite sequences are an image of the reals |
| [`AD.cone_woodin`](SetModel/HODWoodin/ConeWoodin.lean#L154) | for a cone of degrees, the cardinal successor of the reals of the model of a degree is a Woodin cardinal in a model of hereditarily ordinal definable sets (Koellner and Woodin) |
| [`AD.exists_woodinModel`](SetModel/HODWoodin/WoodinModel.lean#L354) | a Prikry extension has an inner model of ZFC with infinitely many Woodin cardinals below `ω₁` of `V` |
| [`WoodinModel.exists_symmetric`](SetModel/Reflection/SymmetricExtension.lean#L203) | the reals of `V` are the reals of a symmetric collapse of that model |

### Suslin sets and reflection

| Lean | Statement |
| --- | --- |
| [`AD.isSemiscale_pnm`](SetModel/Suslin/SecondPeriodicity.lean#L326) | second periodicity for semiscales (Moschovakis) |
| [`AD.ordinal_det`](SetModel/Suslin/OrdinalDeterminacy.lean#L468) | ordinal determinacy for Suslin and co-Suslin payoffs |
| [`AD.bigU_mem`](SetModel/Suslin/WellorderedUnions.lean#L40) | closure of pointclasses under well-ordered unions |
| [`AD.nonempty_suslinTop`](SetModel/Suslin/LargestSuslin.lean#L922) | the largest class of Suslin sets, for a model of determinacy with a set of reals that is not Suslin, inside a larger model in which all its sets of reals are Suslin |
| [`SuslinTop.exists_isGT`](SetModel/Suslin/GoodTree.lean#L310) | a good tree on the largest Suslin cardinal |
| [`hullStatement`](SetModel/Reflection/Main.lean#L356) | the hull theorem: no counterexample to reflection over a symmetric extension |
| [`reflectsGood_SCS`](SetModel/Reflection/Setting.lean#L458) | let `V` be countable with arbitrarily large inaccessible cardinals, and let `L(A, ℝ)` satisfy determinacy and have a good tree on its largest Suslin cardinal: a real formula that holds there for some set of reals holds for a set that is Suslin with its complement |

## Using the library

Add to [`lakefile.toml`](lakefile.toml), with a commit of this repository in place of `<commit>`:

```toml
[[require]]
name = "SetModel"
git = "https://github.com/vltanh/lean4-set-model"
rev = "<commit>"
```

`import SetModel` imports every module.

## Building

The project uses the Lean release in [`lean-toolchain`](lean-toolchain), and Mathlib.

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/linkify_docs.py --check
```

| Directory | Contents |
| --- | --- |
| [`SetModel/SetTheory/`](SetModel/SetTheory) | the axioms, definability, ordinals and cardinals, `L(X)`, elementary submodels, large cardinals |
| [`SetModel/Forcing/`](SetModel/Forcing) | forcing |
| [`SetModel/Ultrapower/`](SetModel/Ultrapower), [`SetModel/StationaryTower/`](SetModel/StationaryTower) | tower ultrafilters and stationary towers |
| [`SetModel/UniversallyBaire/`](SetModel/UniversallyBaire) | universally Baire sets, trees and systems of measures |
| [`SetModel/Determinacy/`](SetModel/Determinacy) | games, the theorem of Martin and Steel, and consequences of the axiom of determinacy |
| [`SetModel/OrdinalDefinability/`](SetModel/OrdinalDefinability), [`SetModel/HODWoodin/`](SetModel/HODWoodin) | ordinal definability, and Woodin cardinals in models of ordinal definable sets |
| [`SetModel/Suslin/`](SetModel/Suslin), [`SetModel/Reflection/`](SetModel/Reflection) | Suslin sets under determinacy, and the reflection theorem |
| [`scripts/`](scripts) | the audit and the tools for this document |

## Credits

The library was written by Claude Code at the request of The-Anh Vu-Le, as the set theory for the
formalization of A. Poveda, *The failure of the Ultimate-L conjecture*
([arXiv:2612.36019](https://arxiv.org/abs/2612.36019)), in
[lean4-ultimate-l](https://github.com/vltanh/lean4-ultimate-l). That repository has the paper's own
results.

Released under the Apache License 2.0.
