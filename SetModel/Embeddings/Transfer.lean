module

public import SetModel.Embeddings.ElementaryMaps
public import SetModel.SetTheory.ModelsOfZFC
public import SetModel.SetTheory.ReflectingExtension
public import SetModel.SetTheory.ConstructibleModel

/-!
# Sufficiently elementary rank-initial segments

Arguments in ZFC often fix an ordinal `ρ` such that `V_ρ` is sufficiently elementary in `V`, that
is, such that `V_ρ` reflects the finitely many formulas that the argument uses. The transfer
principle `transfer` gives, for this purpose, ordinals that reflect all formulas: a first-order
statement holds in all models of ZFC if it holds in the models in which some `V_Θ` that contains the
parameters reflects all formulas. The set `V_Θ` can also be taken closed under the sequences of
length less than a given regular cardinal.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {n : ℕ}

/-- The rank-initial segment `V_Θ` reflects all formulas, and it is closed under the subsets of size
less than `δ`. -/
structure IsCorrect {W : Type u} [L.Structure W] [IsZF W] (Θ δ : W) : Prop where
  isLim : IsLim Θ
  closed : ∀ s, s ⊆ Vs Θ → SizeLt s δ → s ∈ Vs Θ
  reflects : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n), Reflects φ Θ

/-- **Transfer principle.** A first-order statement about the sets `c i` and the regular cardinal
`δ` holds in every model of ZFC if it holds in the models of ZFC that have an ordinal `Θ` such that
`V_Θ` contains the parameters, reflects all formulas, and is closed under the subsets of size less
than `δ`. -/
theorem transfer {P : ∀ A : ZModel.{u}, A → (Fin n → A) → Prop}
    (hP : UP fun A (c : Fin (n + 1) → A) => P A (c 0) fun i => c i.succ)
    (h : ∀ (W : Type u) [L.Structure W] [IsZFC W] (δ : W) (c : Fin n → W) (Θ : W), IsReg δ →
      IsCorrect Θ δ → δ ∈ Θ → (∀ i, c i ∈ Vs Θ) → P ⟨W⟩ δ c)
    {V : Type u} [L.Structure V] [IsZFC V] {δ : V} (hδ : IsReg δ) (c : Fin n → V) :
    P ⟨V⟩ δ c := by
  -- a countable elementary submodel that contains the parameters
  have hV : Infinite V := infinite_of_isZF
  let c' : Fin (n + 1) → V := Fin.cons δ c
  obtain ⟨S, hS, hcard⟩ := Language.exists_elementarySubstructure_card_eq L (Set.range c')
    (Cardinal.aleph0.{0}) le_rfl (by simp)
    (by simpa using card_L_le) (by simp)
  have hSc : Countable S := Cardinal.mk_le_aleph0_iff.1 (by simpa using hcard.le)
  have hSZ : IsZFC S := by
    have : V ⊨ ZFC := models_ZFC
    have h2 : S ⊨ ZFC := inferInstance
    infer_instance
  have hmem : ∀ i, c' i ∈ S := fun i => hS ⟨i, rfl⟩
  let d : Fin (n + 1) → S := fun i => ⟨c' i, hmem i⟩
  have hd : IsReg (d 0) :=
    (UP.map_iff (P := fun A (c : Fin 1 → A) => IsReg (c 0)) (by unfold IsReg; prove_up) S.subtype
      fun _ => d 0).1 hδ
  obtain ⟨α, hα, hdα⟩ := exists_Vs_bound d
  -- an elementary extension with a stage that reflects all formulas
  obtain ⟨W, _, _, _, e, Θ, hΘ, hαΘ, hcl, hr⟩ := exists_reflecting_extension hd α
  have hα' : IsOrd (e α) :=
    (UP.map_iff (P := fun A (c : Fin 1 → A) => IsOrd (c 0)) (by prove_up) e fun _ => α).2 hα
  have hord : ∀ {β : W}, IsOrd β → β ∈ Vs Θ → β ∈ Θ := fun hβ h => by
    rw [← rk_ord hβ]; exact (mem_Vs hΘ.1).1 h
  have hαΘ' := hord hα' hαΘ
  have hdΘ : ∀ i, e (d i) ∈ Vs Θ := fun i => by
    have h1 := (UP.map_iff (P := fun A (c : Fin 2 → A) => c 0 ∈ Vs (c 1)) (by prove_up) e
      ![d i, α]).2 (hdα i)
    exact Vs_mono hα' hΘ.1 (hΘ.1.1 _ hαΘ') _ h1
  have hd' : IsReg (e (d 0)) :=
    (UP.map_iff (P := fun A (c : Fin 1 → A) => IsReg (c 0)) (by unfold IsReg; prove_up) e
      fun _ => d 0).2 hd
  have h1 := h W (e (d 0)) (fun i => e (d i.succ)) Θ hd' ⟨hΘ, hcl, hr⟩
    (hord hd'.1.1 (hdΘ 0)) fun i => hdΘ _
  exact (hP.map_iff S.subtype d).2 ((hP.map_iff e d).1 h1)

end SetModel
