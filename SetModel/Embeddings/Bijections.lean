module

public import SetModel.SetTheory.Cardinals

/-!
# Bijections with ordinals

* `IsBij g ζ z`: `g` is a bijection from `ζ` onto `z`.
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

/-- `g` is a bijection from `ζ` onto `z`. -/
def IsBij (g ζ z : V) : Prop :=
  IsFunc g ζ z ∧ (∀ i, i ∈ ζ → ∀ j, j ∈ ζ → app g i = app g j → i = j) ∧
  ∀ w, w ∈ z → ∃ i, i ∈ ζ ∧ app g i = w

@[defn] protected theorem DP.isBij {a b d : (Fin n → V) → V} (ha : DT a) (hb : DT b)
    (hd : DT d) : DP fun c => IsBij (a c) (b c) (d c) := by unfold IsBij; prove_def

end ZF

/-- A set of size less than a cardinal `δ` is enumerated by an ordinal below `δ`. -/
theorem exists_isBij [IsZFC V] {δ z : V} (hδ : IsCard δ) (hz : SizeLt z δ) :
    ∃ ζ, ζ ∈ δ ∧ ∃ g, IsBij g ζ z := by
  obtain ⟨ζ, g, hζ, hg, hran, hinj⟩ := exists_ordinal_enum z
  have hgz : IsFunc g ζ z := hg.isFunc fun ξ hξ => hran ▸ mem_ran.2 ⟨ξ, hg.opair_app_mem hξ⟩
  refine ⟨ζ, (hζ.mem_or_subset hδ.1).resolve_right fun h => ?_, g, hgz,
    fun i hi j hj h => hinj i j hi hj h, fun w hw => ?_⟩
  · obtain ⟨α, hα, h1⟩ := hz
    exact hδ.2 α hα (((leC_of_subset h).trans ⟨g, hgz, hinj⟩).trans h1)
  · rw [← hran] at hw
    obtain ⟨i, hi⟩ := mem_ran.1 hw
    have h1 := (opair_mem_prod.1 (hgz.1 _ hi)).1
    exact ⟨i, h1, ((hgz.opair_mem_iff h1).1 hi).symm⟩

end SetModel
