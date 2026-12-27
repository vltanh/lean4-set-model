module

public import SetModel.SetTheory.Cardinals

/-!
# Bijections

* `IsBij f x y`: `f` is a bijection from `x` to `y`.
* `IsBij.exists_inv`, `IsBij.trans`: inverses and compositions.
* `exists_isBij`: a set of size less than a cardinal `δ` is the image of an ordinal below `δ` under
  a bijection.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- `f` is a bijection from `x` to `y`. -/
def IsBij (f x y : V) : Prop :=
  IsInj f x y ∧ ∀ b, b ∈ y → ∃ a, a ∈ x ∧ app f a = b

@[defn] protected theorem DP.isBij {a b d : (Fin n → V) → V} (ha : DT a) (hb : DT b)
    (hd : DT d) : DP fun c => IsBij (a c) (b c) (d c) := by unfold IsBij; prove_def

/-- The inverse of a bijection. -/
theorem IsBij.exists_inv {f x y : V} (h : IsBij f x y) :
    ∃ g, IsBij g y x ∧ (∀ a, a ∈ x → app g (app f a) = a) ∧ ∀ b, b ∈ y → app f (app g b) = b := by
  obtain ⟨g, hg, hg'⟩ := exists_fn_of_unique (R := fun b a => a ∈ x ∧ app f a = b) y h.2
    (fun b _ a a' h1 h2 => h.1.2 a a' h1.1 h2.1 (h1.2.trans h2.2.symm)) (by prove_def)
  have h1 : ∀ a, a ∈ x → app g (app f a) = a := fun a ha => by
    obtain ⟨h2, h3⟩ := hg' _ (h.1.1.app_mem ha)
    exact h.1.2 _ _ h2 ha h3
  exact ⟨g, ⟨⟨hg.isFunc fun b hb => (hg' b hb).1, fun b b' hb hb' e => by
    rw [← (hg' b hb).2, ← (hg' b' hb').2, e]⟩, fun a ha => ⟨_, h.1.1.app_mem ha, h1 a ha⟩⟩, h1,
    fun b hb => (hg' b hb).2⟩

theorem IsBij.trans {f g x y z : V} (h : IsBij f x y) (h' : IsBij g y z) :
    IsBij (lam x fun a => app g (app f a)) x z := by
  have h1 : ∀ a, a ∈ x → app (lam x fun a => app g (app f a)) a = app g (app f a) :=
    fun a ha => app_lam ha
  refine ⟨⟨(isFn_lam _).isFunc fun a ha => ?_, fun a b ha hb e => ?_⟩, fun c hc => ?_⟩
  · rw [h1 a ha]; exact h'.1.1.app_mem (h.1.1.app_mem ha)
  · rw [h1 a ha, h1 b hb] at e
    exact h.1.2 a b ha hb (h'.1.2 _ _ (h.1.1.app_mem ha) (h.1.1.app_mem hb) e)
  · obtain ⟨b, hb, rfl⟩ := h'.2 c hc
    obtain ⟨a, ha, rfl⟩ := h.2 b hb
    exact ⟨a, ha, h1 a ha⟩

end ZF

/-- A set of size less than a cardinal `δ` is enumerated by an ordinal below `δ`. -/
theorem exists_isBij [IsZFC V] {δ z : V} (hδ : IsCard δ) (hz : SizeLt z δ) :
    ∃ ζ, ζ ∈ δ ∧ ∃ g, IsBij g ζ z := by
  obtain ⟨ζ, g, hζ, hg, hran, hinj⟩ := exists_ordinal_enum z
  have hgz : IsFunc g ζ z := hg.isFunc fun ξ hξ => hran ▸ mem_ran.2 ⟨ξ, hg.opair_app_mem hξ⟩
  refine ⟨ζ, (hζ.mem_or_subset hδ.1).resolve_right fun h => ?_, g, ⟨hgz, hinj⟩, fun w hw => ?_⟩
  · obtain ⟨α, hα, h1⟩ := hz
    exact hδ.2 α hα (((leC_of_subset h).trans ⟨g, hgz, hinj⟩).trans h1)
  · rw [← hran] at hw
    obtain ⟨i, hi⟩ := mem_ran.1 hw
    have h1 := (opair_mem_prod.1 (hgz.1 _ hi)).1
    exact ⟨i, h1, ((hgz.opair_mem_iff h1).1 hi).symm⟩

end SetModel
