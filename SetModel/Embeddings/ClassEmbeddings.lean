module

public import SetModel.Embeddings.InnerModels
public import SetModel.SetTheory.ReflectingExtension
public import SetModel.StationaryTower.HullPair

/-!
# Elementary embeddings of the universe

Let `j` be an elementary embedding of a model `V` of ZFC in a transitive class `M`. The structure
`(M, ∈)` is a model of ZFC (`IsEmbedding.isZFC`), and a statement that is given by one formula is
true in `M` at `j(c)` exactly if it is true in `V` at `c` (`IsEmbedding.up_iff`). The class `M`
contains all ordinals, `α ≤ j(α)` for every ordinal `α`, and `j(σ) = j[σ]` for every countable set
`σ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

namespace IsEmbedding

variable {j : V → V} {M : V → Prop} (hj : IsEmbedding j M)

/-- The embedding, as a map to the structure `(M, ∈)`. -/
def toFun (x : V) : classSub M := ⟨j x, hj.mem x⟩

@[simp] theorem coe_toFun (x : V) : (hj.toFun x : V) = j x := rfl

/-- The embedding, as an elementary embedding of structures. -/
def toEmb : V ↪ₑ[L] classSub M :=
  elemOf hj.toFun fun _ φ x => (rC_iff φ fun i => hj.toFun (x i)).symm.trans (hj.elem φ x)

@[simp] theorem toEmb_apply (x : V) : hj.toEmb x = hj.toFun x := rfl

include hj

/-- The embedding and the class are definable, also after substitution. -/
theorem dt {m : ℕ} {f : (Fin m → V) → V} (hf : DT f) : DT fun c => j (f c) :=
  hj.def_j.subst (t := ![f]) fun i => by fin_cases i; exact hf

theorem dp {m : ℕ} {f : (Fin m → V) → V} (hf : DT f) : DP fun c => M (f c) :=
  DP.comp₁ hj.def_M hf

end IsEmbedding

namespace IsEmbedding

variable [IsZFC V] {j : V → V} {M : V → Prop} (hj : IsEmbedding j M)

include hj

/-- The class `M` is a model of ZFC. -/
theorem isZFC : IsZFC (classSub M) := by
  have : classSub M ⊨ ZFC := (hj.toEmb.theory_model_iff ZFC).1 models_ZFC
  infer_instance

/-- A statement given by one formula is true in `M` at `j(c)` exactly if it is true at `c`. -/
theorem up_iff [IsZF (classSub M)] {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : UP P)
    (c : Fin n → V) : P ⟨classSub M⟩ (fun i => hj.toFun (c i)) ↔ P ⟨V⟩ c :=
  hP.map_iff hj.toEmb c

/-- The value in `M` of a function given by one formula. -/
theorem ut_eq [IsZF (classSub M)] {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (c : Fin n → V) : (f ⟨classSub M⟩ (fun i => hj.toFun (c i)) : classSub M) =
      hj.toFun (f ⟨V⟩ c) := (hf.map_eq hj.toEmb c).symm

theorem mem_iff {x y : V} : j x ∈ j y ↔ x ∈ y := by
  have := hj.isZFC
  exact coe_mem_coe.trans (hj.up_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) ![x, y])

theorem inj {x y : V} : j x = j y ↔ x = y := by
  have := hj.isZFC
  exact (Subtype.ext_iff (a1 := hj.toFun x) (a2 := hj.toFun y)).symm.trans
    (hj.up_iff (P := fun _ c => c 0 = c 1) (by prove_up) ![x, y])

theorem subset_iff {x y : V} : j x ⊆ j y ↔ x ⊆ y := by
  have := hj.isZFC
  exact ((classEmb hj.trans).subset_iff (x := hj.toFun x) (y := hj.toFun y)).trans
    (hj.up_iff (P := fun _ c => c 0 ⊆ c 1) (by prove_up) ![x, y])

theorem isOrd_iff {x : V} : IsOrd (j x) ↔ IsOrd x := by
  have := hj.isZFC
  exact ((classEmb hj.trans).isOrd_iff (x := hj.toFun x)).trans
    (hj.up_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) ![x])

theorem isFn_iff {f x : V} : IsFn (j f) (j x) ↔ IsFn f x := by
  have := hj.isZFC
  exact ((classEmb hj.trans).isFn_iff (f := hj.toFun f) (x := hj.toFun x)).trans
    (hj.up_iff (P := fun _ c => IsFn (c 0) (c 1)) (by prove_up) ![f, x])

theorem isFunc_iff {f x y : V} : IsFunc (j f) (j x) (j y) ↔ IsFunc f x y := by
  have := hj.isZFC
  exact ((classEmb hj.trans).isFunc_iff (f := hj.toFun f) (x := hj.toFun x)
    (y := hj.toFun y)).trans
    (hj.up_iff (P := fun _ c => IsFunc (c 0) (c 1) (c 2)) (by prove_up) ![f, x, y])

theorem map_empty : j ∅ = ∅ := by
  have := hj.isZFC
  have h := hj.ut_eq (f := fun _ _ => ∅) (by prove_up) (![] : Fin 0 → V)
  exact (congrArg (classEmb hj.trans) h).symm.trans (classEmb hj.trans).map_empty

theorem map_omega : j omega = omega := by
  have := hj.isZFC
  have h := hj.ut_eq (f := fun _ _ => SetModel.omega) (by prove_up) (![] : Fin 0 → V)
  exact (congrArg (classEmb hj.trans) h).symm.trans (classEmb hj.trans).map_omega

theorem map_succ (x : V) : j (succ x) = succ (j x) := by
  have := hj.isZFC
  have h := hj.ut_eq (f := fun _ c => succ (c 0)) (by prove_up) ![x]
  exact (congrArg (classEmb hj.trans) h).symm.trans ((classEmb hj.trans).map_succ _)

theorem map_app (f x : V) : j (app f x) = app (j f) (j x) := by
  have := hj.isZFC
  have h := hj.ut_eq (f := fun _ c => app (c 0) (c 1)) (by prove_up) ![f, x]
  exact (congrArg (classEmb hj.trans) h).symm.trans ((classEmb hj.trans).map_app _ _)

theorem map_ran (f : V) : j (ran f) = ran (j f) := by
  have := hj.isZFC
  have h := hj.ut_eq (f := fun _ c => ran (c 0)) (by prove_up) ![f]
  exact (congrArg (classEmb hj.trans) h).symm.trans ((classEmb hj.trans).map_ran _)

theorem map_inter (x y : V) : j (x ∩ y) = j x ∩ j y := by
  have := hj.isZFC
  have h := hj.ut_eq (f := fun _ c => c 0 ∩ c 1) (by prove_up) ![x, y]
  exact (congrArg (classEmb hj.trans) h).symm.trans ((classEmb hj.trans).map_inter _ _)

theorem map_sdiff (x y : V) : j (x \ y) = j x \ j y := by
  have := hj.isZFC
  have h := hj.ut_eq (f := fun _ c => c 0 \ c 1) (by prove_up) ![x, y]
  exact (congrArg (classEmb hj.trans) h).symm.trans ((classEmb hj.trans).map_sdiff _ _)

/-- An ordinal is at most its image. -/
theorem subset_map {α : V} (hα : IsOrd α) : α ⊆ j α := by
  have hd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => j (f c) := hj.dt
  by_contra h
  obtain ⟨α, hα, h1, hmin⟩ := hα.exists_least (P := fun α => ¬ α ⊆ j α) h
  have h2 : j α ∈ α := (hα.mem_or_subset (hj.isOrd_iff.2 hα)).elim
    (fun h3 => absurd ((hj.isOrd_iff.2 hα).1 _ h3) h1)
    fun h3 => ((hj.isOrd_iff.2 hα).subset_iff hα).1 h3 |>.elim id fun h4 =>
      absurd (by rw [h4]; exact Subset.refl _) h1
  have h3 := hmin _ h2
  rw [not_not] at h3
  exact mem_irrefl _ (h3 _ (hj.mem_iff.2 h2))

/-- The class `M` contains all ordinals. -/
theorem ord_mem {α : V} (hα : IsOrd α) : M α := by
  rcases (hα.subset_iff (hj.isOrd_iff.2 hα)).1 (hj.subset_map hα) with h | h
  · exact hj.trans _ _ (hj.mem α) h
  · exact h ▸ hj.mem α

/-- The natural numbers are fixed. -/
theorem map_nat {k : V} (hk : k ∈ (omega : V)) : j k = k := by
  have hd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => j (f c) := hj.dt
  refine omega_induction (P := fun k => j k = k) (by prove_def) hj.map_empty (fun k _ h => ?_) hk
  rw [hj.map_succ, h]

/-- The image of a countable set consists of the images of its elements. -/
theorem mem_map_of_countable {σ : V} (hσ : σ ≼ᶜ omega) {z : V} :
    z ∈ j σ ↔ ∃ x, x ∈ σ ∧ z = j x := by
  refine ⟨fun hz => ?_, fun ⟨x, hx, h⟩ => h ▸ hj.mem_iff.2 hx⟩
  obtain ⟨g, hg, hinj⟩ := hσ
  have := hj.isZFC
  have hinj' : IsInj (j g) (j σ) omega := by
    have h1 := (hj.up_iff (P := fun _ c => IsInj (c 0) (c 1) SetModel.omega)
      (by unfold IsInj; prove_up) ![g, σ]).2 ⟨hg, hinj⟩
    have h2 := ((classEmb hj.trans).isInj_iff (f := hj.toFun g) (x := hj.toFun σ)
      (y := SetModel.omega)).2 h1
    rwa [EndEmb.map_omega] at h2
  have hn := hinj'.1.app_mem hz
  have h3 : ∃ x, x ∈ σ ∧ app g x = app (j g) z := by
    have h4 := (hj.up_iff (P := fun _ c => ∃ x, x ∈ c 1 ∧ app (c 0) x = c 2) (by prove_up)
      ![g, σ, app (j g) z]).1 ⟨⟨z, hj.trans _ _ (hj.mem σ) hz⟩, coe_mem_coe.1 hz, ?_⟩
    · exact h4
    · refine Subtype.ext (((classEmb hj.trans).map_app (hj.toFun g) _).trans ?_)
      exact (hj.map_nat hn).symm
  obtain ⟨x, hx, h4⟩ := h3
  refine ⟨x, hx, hinj'.2 _ _ hz (hj.mem_iff.2 hx) ?_⟩
  rw [← hj.map_app, h4, hj.map_nat hn]

end IsEmbedding

end SetModel
