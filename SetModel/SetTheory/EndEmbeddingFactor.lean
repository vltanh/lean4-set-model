module

public import SetModel.SetTheory.EndEmbedding

/-!
# Factoring end embeddings

* `EndEmb.factor`: an end embedding whose range is contained in the range of another one factors
  through it.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel.EndEmb

universe u v w

variable {A : Type u} {B : Type v} {U : Type w} [L.Structure A] [L.Structure B] [L.Structure U]

/-- An end embedding whose range is contained in the range of another one factors through it. -/
noncomputable def factor (a : EndEmb A U) (b : EndEmb B U) (h : ∀ x, ∃ y, b y = a x) :
    EndEmb A B where
  toFun x := (h x).choose
  mem_iff' x y := by rw [← b.mem_iff, (h x).choose_spec, (h y).choose_spec, a.mem_iff]
  inj x y hxy := a.inj ((h x).choose_spec.symm.trans ((congrArg b hxy).trans (h y).choose_spec))
  exists_eq' x u hu := by
    have h1 : b u ∈ b (h x).choose := b.mem_iff.2 hu
    rw [(h x).choose_spec] at h1
    obtain ⟨w, -, h2⟩ := a.mem_map.1 h1
    exact ⟨w, b.inj (h2.trans (h w).choose_spec.symm)⟩

theorem factor_spec (a : EndEmb A U) (b : EndEmb B U) (h : ∀ x, ∃ y, b y = a x) (x : A) :
    b (a.factor b h x) = a x :=
  (h x).choose_spec

end SetModel.EndEmb

