module

public import SetModel.Embeddings.Cofinality
public import SetModel.OrdinalDefinability.HOD

/-!
# Successor cardinals, singular cardinals and well-orders

* `cardSucc_spec`: for an infinite set `x`, the ordinals below `cardSucc x` are those that inject
  into `x`, and `cardSucc x` is regular.
* `isSing_cardSuccOmega`: the cardinal `κ^{+ω}` is singular.
* `exists_small_cofinal`: an ordinal that injects into a singular cardinal `θ` has a cofinal subset
  of size less than `θ`.
* `exists_isWellOn_univ`: every set has a well-order.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

theorem cardSucc_spec {x : V} (h : omega ≼ᶜ x) :
    SmallCard (cardSucc x) ∧ ∀ α, α ∈ cardSucc x ↔ IsOrd α ∧ α ≼ᶜ x := by
  obtain ⟨μ, hμ, h1⟩ := exists_succCard h
  have h2 : ¬ μ ≼ᶜ x := fun h3 => mem_irrefl μ ((h1 μ).2 ⟨hμ.isOrd, h3⟩)
  obtain ⟨h3, h4, h5⟩ := lst_spec (P := fun μ => ¬ μ ≼ᶜ x) hμ.isOrd h2
  have h6 : cardSucc x = μ := by
    change IsOrd (cardSucc x) at h3
    change ¬ cardSucc x ≼ᶜ x at h4
    rcases h3.trichotomy hμ.isOrd with h7 | h7 | h7
    · exact absurd ((h1 _).1 h7).2 h4
    · exact h7
    · exact absurd h2 (h5 μ h7)
  rw [h6]; exact ⟨hμ, h1⟩

theorem isCard_cardSucc {x : V} (h : omega ≼ᶜ x) : IsCard (cardSucc x) := by
  obtain ⟨h1, h2⟩ := cardSucc_spec h
  exact ⟨h1.isOrd, fun α hα h3 => mem_irrefl _ ((h2 _).2 ⟨h1.isOrd, h3.trans ((h2 α).1 hα).2⟩)⟩

theorem mem_cardSucc_self {κ : V} (hκ : IsOrd κ) (h : omega ⊆ κ) : κ ∈ cardSucc κ :=
  ((cardSucc_spec (leC_of_subset h)).2 κ).2 ⟨hκ, .refl κ⟩

theorem succ_leC_of_leC {α κ : V} (hα : IsOrd α) (hκ : omega ≼ᶜ κ) (h : α ≼ᶜ κ) : succ α ≼ᶜ κ :=
  let ⟨h1, h2⟩ := cardSucc_spec hκ
  ((h2 _).1 (h1.succ_mem ((h2 α).2 ⟨hα, h⟩))).2

section Omega

variable {κ : V} (hκ : IsCard κ) (h : omega ⊆ κ)

include hκ h

theorem natRec_cardSucc {k : V} (hk : k ∈ (omega : V)) :
    IsCard (natRec κ (fun _ y => cardSucc y) k) ∧ κ ⊆ natRec κ (fun _ y => cardSucc y) k := by
  refine omega_induction (P := fun k => IsCard (natRec κ (fun _ y => cardSucc y) k) ∧
    κ ⊆ natRec κ (fun _ y => cardSucc y) k) (by prove_def) ?_ (fun k hk ih => ?_) hk
  · rw [natRec_empty (by prove_def)]; exact ⟨hκ, Subset.refl κ⟩
  · rw [natRec_succ (by prove_def) hk]
    have h1 := isCard_cardSucc (leC_of_subset fun z hz => ih.2 z (h z hz))
    exact ⟨h1, fun z hz => h1.1.trans (ih.2 z hz)
      (mem_cardSucc_self ih.1.1 fun z hz => ih.2 z (h z hz))⟩

theorem natRec_cardSucc_mem {k : V} (hk : k ∈ (omega : V)) :
    natRec κ (fun _ y => cardSucc y) k ∈ natRec κ (fun _ y => cardSucc y) (succ k) := by
  have h1 := natRec_cardSucc hκ h hk
  rw [natRec_succ (by prove_def) hk]
  exact mem_cardSucc_self h1.1.1 fun z hz => h1.2 z (h z hz)

omit hκ h in
theorem mem_cardSuccOmega {z : V} : z ∈ cardSuccOmega κ ↔
    ∃ k, k ∈ (omega : V) ∧ z ∈ natRec κ (fun _ y => cardSucc y) k := by
  rw [cardSuccOmega]; exact mem_bigU (by prove_def)

theorem self_mem_cardSuccOmega : κ ∈ cardSuccOmega κ := by
  refine mem_cardSuccOmega.2 ⟨succ ∅, succ_mem_omega empty_mem_omega, ?_⟩
  have h1 := natRec_cardSucc_mem hκ h empty_mem_omega
  rwa [natRec_empty (by prove_def)] at h1

/-- The cardinal `κ^{+ω}` is singular. -/
theorem isSing_cardSuccOmega : IsSing (cardSuccOmega κ) := by
  have hm := fun z => mem_cardSuccOmega (κ := κ) (z := z)
  have hO : IsOrd (cardSuccOmega κ) := by
    refine ⟨fun y hy z hz => ?_, fun y hy => ?_⟩
    · obtain ⟨k, hk, h1⟩ := (hm y).1 hy
      exact (hm z).2 ⟨k, hk, (natRec_cardSucc hκ h hk).1.1.trans hz h1⟩
    · obtain ⟨k, hk, h1⟩ := (hm y).1 hy
      exact ((natRec_cardSucc hκ h hk).1.1.mem h1).1
  have hself := self_mem_cardSuccOmega hκ h
  refine ⟨⟨hO, fun α hα h1 => ?_⟩, fun z hz => hO.trans (h z hz) hself, fun hreg => ?_⟩
  · obtain ⟨k, hk, h2⟩ := (hm α).1 hα
    exact (natRec_cardSucc hκ h hk).1.2 α h2
      ((leC_of_subset fun z hz => (hm z).2 ⟨k, hk, hz⟩).trans h1)
  · have hω : omega ∈ cardSuccOmega κ := isOrd_omega.mem_of_subset_of_mem hO h hself
    obtain ⟨β, hβ, h1⟩ := hreg.2 omega hω (lam omega (natRec κ fun _ y => cardSucc y))
      ((isFn_lam _).isFunc fun k hk => by
        rw [app_lam hk]
        exact (hm _).2 ⟨succ k, succ_mem_omega hk, natRec_cardSucc_mem hκ h hk⟩)
    obtain ⟨k, hk, h2⟩ := (hm β).1 hβ
    have h3 := h1 k hk
    rw [app_lam hk] at h3
    exact mem_asymm h2 h3

end Omega

/-- An ordinal that injects into a singular cardinal `θ` has a cofinal subset of size less than `θ`.
-/
theorem exists_small_cofinal {θ ε : V} (hθ : IsSing θ) (hε : IsOrd ε) (h : ε ≼ᶜ θ) :
    ∃ σ, σ ⊆ ε ∧ SizeLt σ θ ∧ ∀ β, β ∈ ε → ∃ η, η ∈ σ ∧ β ⊆ η := by
  obtain ⟨g, hg, hinj⟩ := h
  have hθO := hθ.1.1
  -- an unbounded function on a smaller ordinal
  obtain ⟨α, hα, f, hf, hunb⟩ : ∃ α, α ∈ θ ∧ ∃ f, IsFunc f α θ ∧
      ∀ β, β ∈ θ → ∃ ξ, ξ ∈ α ∧ β ⊆ app f ξ := by
    by_contra hcon
    refine hθ.2.2 ⟨hθ.1.isLim hθ.2.1, fun α hα f hf => ?_⟩
    by_contra h1
    refine hcon ⟨α, hα, f, hf, fun β hβ => ?_⟩
    by_contra h2
    push Not at h2
    exact h1 ⟨β, hβ, fun ξ hξ => ((hθO.mem (hf.app_mem hξ)).mem_or_subset
      (hθO.mem hβ)).resolve_right (h2 ξ hξ)⟩
  -- the part of `ε` that is mapped below `f(ξ) + 1`
  let A : V → V := fun ξ => sep ε fun β => app g β ⊆ app f ξ
  have hA : ∀ ξ β, β ∈ A ξ ↔ β ∈ ε ∧ app g β ⊆ app f ξ := fun ξ β => mem_sep
  have hAs : ∀ ξ, ξ ∈ α → SizeLt (A ξ) θ := fun ξ hξ => by
    have h1 := hf.app_mem hξ
    refine ⟨succ (app f ξ), (hθ.1.isLim hθ.2.1).2.2 _ h1, leC_of (F := fun β => app g β)
      (fun β hβ => ?_) fun a b ha hb h2 => hinj a b ((hA ξ a).1 ha).1 ((hA ξ b).1 hb).1 h2⟩
    obtain ⟨h2, h3⟩ := (hA ξ β).1 hβ
    exact ((hθO.mem (hg.app_mem h2)).mem_succ_iff (hθO.mem h1)).2 h3
  by_cases hc : ∃ ξ, ξ ∈ α ∧ ∀ β, β ∈ ε → ∃ η, η ∈ A ξ ∧ β ⊆ η
  · obtain ⟨ξ, hξ, h1⟩ := hc
    exact ⟨A ξ, fun β hβ => ((hA ξ β).1 hβ).1, hAs ξ hξ, h1⟩
  · push Not at hc
    have hAd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => A (f c) := fun hf => by
      change DT fun c => sep _ _; prove_def
    obtain ⟨b, hb, hb'⟩ := exists_fn (R := fun ξ β => β ∈ ε ∧ ∀ η, η ∈ A ξ → ¬ β ⊆ η) α hc
    refine ⟨repl α fun ξ => app b ξ, fun z hz => ?_, ⟨α, hα, repl_leC α⟩, fun β hβ => ?_⟩
    · obtain ⟨ξ, hξ, rfl⟩ := (mem_repl).1 hz; exact (hb' ξ hξ).1
    · obtain ⟨ξ, hξ, h1⟩ := hunb _ (hg.app_mem hβ)
      obtain ⟨h2, h3⟩ := hb' ξ hξ
      refine ⟨app b ξ, (mem_repl).2 ⟨ξ, hξ, rfl⟩, ?_⟩
      exact (hε.mem h2).1 β (((hε.mem hβ).mem_or_subset (hε.mem h2)).resolve_right
        (h3 β ((hA ξ β).2 ⟨hβ, h1⟩)))

/-- Every set has a well-order. -/
theorem exists_isWellOn_univ (S : V) : ∃ R, IsWellOn R S := by
  obtain ⟨κ, hκ, ⟨i, hi, hinj⟩, -⟩ := exists_card S
  have hR : ∀ x y, x ∈ S → y ∈ S → (opair x y ∈ sep (prod S S) (fun z => ∃ x y, z = opair x y ∧
      app i x ∈ app i y) ↔ app i x ∈ app i y) := fun x y hx hy => by
    rw [mem_sep, opair_mem_prod]
    constructor
    · rintro ⟨-, x', y', h1, h2⟩
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h1; exact h2
    · exact fun h => ⟨⟨hx, hy⟩, x, y, rfl, h⟩
  have hO : ∀ x, x ∈ S → IsOrd (app i x) := fun x hx => hκ.1.mem (hi.app_mem hx)
  refine ⟨sep (prod S S) fun z => ∃ x y, z = opair x y ∧ app i x ∈ app i y,
    fun x hx y hy z hz h1 h2 => ?_, fun x hx y hy => ?_, fun B hB hne => ?_⟩
  · rw [hR _ _ hx hy] at h1; rw [hR _ _ hy hz] at h2; rw [hR _ _ hx hz]
    exact (hO z hz).trans h1 h2
  · rw [hR _ _ hx hy, hR _ _ hy hx]
    rcases (hO x hx).trichotomy (hO y hy) with h | h | h
    · exact .inl h
    · exact .inr (.inl (hinj x y hx hy h))
    · exact .inr (.inr h)
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨α, hα, ⟨x, hx, rfl⟩, hmin⟩ := (hO x₀ (hB _ hx₀)).exists_least
      (P := fun α => ∃ x, x ∈ B ∧ α = app i x) ⟨x₀, hx₀, rfl⟩
    refine ⟨x, hx, fun y hy h => ?_⟩
    rw [hR _ _ (hB _ hy) (hB _ hx)] at h
    exact hmin _ h ⟨y, hy, rfl⟩

/-- A finite set of ordinals belongs to `HOD_{Y}`. -/
theorem HD.of_fins {Y X s : V} (hs : s ∈ fins X) (h : ∀ α, α ∈ s → IsOrd α) :
    HD Y s := by
  refine (fins_induction (P := fun s => (∀ α, α ∈ s → IsOrd α) → HD Y s) (fun _ => HD.empty)
    (fun s x _ _ ih h => ?_) hs) h
  have hx : HD Y x := .ord (h x (mem_union.2 (.inr (mem_upair.2 (.inl rfl)))))
  exact (ih fun α hα => h α (mem_union.2 (.inl hα))).union (hx.upair hx)

end SetModel
