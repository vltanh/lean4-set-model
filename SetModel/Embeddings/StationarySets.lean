module

public import SetModel.Embeddings.Cofinality
public import SetModel.SetTheory.Club

/-!
# Stationary subsets of regular cardinals

For an uncountable regular cardinal `μ`, a set is stationary in `μ` if and only if it contains a
closure point of every function from `μ` to `μ` (`isStationary_iff`). The set of the limit ordinals
below `μ` of cofinality `ω` is stationary (`isStationary_cofOmega`), and a regressive or bounded
function on a stationary set is constant on a stationary subset (`IsStationary.fodor`).

For an ordinal `δ` of uncountable cofinality (`UncountableCof`), the limit points of a cofinal
subset form a closed unbounded set (`UncountableCof.isClubIn_limPts`). Hence disjoint stationary
subsets of `δ` are at most as many as the elements of any cofinal subset of `δ`
(`UncountableCof.leC_of_stationary`), and a stationary subset of `δ ∩ cof(ω)` meets every `ω`-club
(`IsOmegaClub.exists_mem`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {μ S T : V}

/-- The nonzero closure points of a function from `μ` to `μ` form a closed unbounded set. -/
theorem isClubIn_closurePoints (hμ : SmallCard μ) {f : V} (hf : IsFunc f μ μ) :
    IsClubIn (sep μ fun α => ∅ ∈ α ∧ ∀ β, β ∈ α → app f β ∈ α) μ := by
  have hO := hμ.isOrd
  have hmem : ∀ α, α ∈ sep μ (fun α => ∅ ∈ α ∧ ∀ β, β ∈ α → app f β ∈ α) ↔
      α ∈ μ ∧ ∅ ∈ α ∧ ∀ β, β ∈ α → app f β ∈ α := fun α => mem_sep
  refine ⟨fun α hα => ((hmem α).1 hα).1, fun α hα => ?_, fun α hα h0 h => ?_⟩
  · obtain ⟨β, hβ, hβμ, h0, h1⟩ := (statO_cof hμ).tail hμ hα f hf
    have h2 := ((mem_sep (P := fun β => α ∈ β)).1 hβ).2
    exact ⟨β, (hmem β).2 ⟨hβμ, isOrd_empty.mem_of_subset_of_mem (hO.mem hβμ)
      (fun z hz => (notMem_empty z hz).elim) h2, h1⟩, h2⟩
  · refine (hmem α).2 ⟨hα, h0, fun β hβ => ?_⟩
    obtain ⟨η, hη, hηα, hβη⟩ := h β hβ
    exact (hO.mem hα).trans (((hmem η).1 hη).2.2 β hβη) hηα

/-- Stationarity in terms of closure points of functions. -/
theorem isStationary_iff (hμ : SmallCard μ) : IsStationary S μ ↔ StatO μ S := by
  have hO := hμ.isOrd
  constructor
  · intro h f hf
    obtain ⟨α, hα, hαC⟩ := h _ (isClubIn_closurePoints hμ hf)
    obtain ⟨h1, h0, h2⟩ := (mem_sep (P := fun α => ∅ ∈ α ∧ ∀ β, β ∈ α → app f β ∈ α)).1 hαC
    exact ⟨α, hα, h1, ⟨∅, h0⟩, h2⟩
  · intro h C hC
    obtain ⟨f, hf, hf'⟩ := exists_fn (R := fun α β => β ∈ C ∧ α ∈ β) μ hC.2.1
    obtain ⟨α, hα, hαμ, ⟨β, hβ⟩, h1⟩ := h f (hf.isFunc fun α hα => hC.1 _ (hf' α hα).1)
    have hαO := hO.mem hαμ
    refine ⟨α, hα, hC.2.2 α hαμ (isOrd_empty.mem_of_subset_of_mem hαO
      (fun z hz => (notMem_empty z hz).elim) hβ) fun β hβ => ?_⟩
    obtain ⟨h2, h3⟩ := hf' β (hO.trans hβ hαμ)
    exact ⟨_, h2, h1 β hβ, h3⟩

theorem IsStationary.mono (h : IsStationary S μ) (hST : S ⊆ T) : IsStationary T μ := fun C hC =>
  let ⟨α, h1, h2⟩ := h C hC; ⟨α, hST α h1, h2⟩

/-- The part of a stationary set above an ordinal is stationary. -/
theorem IsStationary.tail (hμ : SmallCard μ) (h : IsStationary S μ) {β : V} (hβ : β ∈ μ) :
    IsStationary (sep S fun α => β ∈ α) μ :=
  (isStationary_iff hμ).2 (((isStationary_iff hμ).1 h).tail hμ hβ)

/-- **Fodor's lemma**, for functions that are regressive or bounded. -/
theorem IsStationary.fodor (hμ : SmallCard μ) (hS : IsStationary S μ) {l : V} (hl : l ∈ μ)
    {h : V → V} (hr : ∀ α, α ∈ S → h α ∈ α ∨ h α ∈ l)
    (hh : DT fun c : Fin 1 → V => h (c 0) := by prove_def) :
    ∃ γ, γ ∈ μ ∧ IsStationary (sep S fun α => h α = γ) μ := by
  obtain ⟨γ, hγ, h1⟩ := ((isStationary_iff hμ).1 hS).fodor hμ hl hh hr
  exact ⟨γ, hγ, (isStationary_iff hμ).2 h1⟩

/-- The set of the limit ordinals below `μ` of cofinality `ω` is stationary. -/
theorem isStationary_cofOmega (hμ : SmallCard μ) : IsStationary (cofOmega μ) μ := by
  refine (isStationary_iff hμ).2 fun f hf => ?_
  obtain ⟨α, hα, hαμ, ⟨β, hβ⟩, h1⟩ := statO_cof hμ f hf
  exact ⟨α, mem_cofOmega.2 ⟨hαμ, isOrd_empty.mem_of_subset_of_mem (hμ.isOrd.mem hαμ)
    (fun z hz => (notMem_empty z hz).elim) hβ, (mem_cofw.1 hα).2⟩, hαμ, ⟨β, hβ⟩, h1⟩

/-- A regular cardinal is stationary in itself. -/
theorem isStationary_self (hμ : SmallCard μ) : IsStationary μ μ :=
  (isStationary_cofOmega hμ).mono fun _ h => (mem_cofOmega.1 h).1

/-- A stationary set is unbounded. -/
theorem IsStationary.exists_mem (hμ : SmallCard μ) (h : IsStationary S μ) {β : V} (hβ : β ∈ μ) :
    ∃ α, α ∈ S ∧ α ∈ μ ∧ β ∈ α := by
  obtain ⟨α, h1, h2, -⟩ := (isStationary_iff hμ).1 (h.tail hμ hβ) (lam μ fun β => β)
    ((isFn_lam _).isFunc fun β hβ => by rwa [app_lam hβ])
  obtain ⟨h3, h4⟩ := (mem_sep (P := fun α => β ∈ α)).1 h1
  exact ⟨α, h3, h2, h4⟩

/-! ### Ordinals of uncountable cofinality -/

/-- The nonzero ordinal `δ` has uncountable cofinality: its countable subsets are bounded. -/
def UncountableCof (δ : V) : Prop :=
  IsOrd δ ∧ ∅ ∈ δ ∧ ∀ a, a ⊆ δ → a ≼ᶜ omega → ∃ β, β ∈ δ ∧ ∀ η, η ∈ a → η ∈ β

/-- An uncountable regular cardinal has uncountable cofinality. -/
theorem SmallCard.uncountableCof (hμ : SmallCard μ) : UncountableCof μ :=
  ⟨hμ.isOrd, hμ.isOrd.trans empty_mem_omega hμ.2.1, fun _ ha haω =>
    hμ.bounded ⟨omega, hμ.2.1, haω⟩ (F := fun x => x) (by prove_def) ha⟩

/-- The limit points of the set `a` below `δ`. -/
noncomputable def limPts (a δ : V) : V :=
  sep δ fun p => ∅ ∈ p ∧ ∀ β, β ∈ p → ∃ η, η ∈ a ∧ η ∈ p ∧ β ∈ η

theorem mem_limPts {a δ p : V} : p ∈ limPts a δ ↔
    p ∈ δ ∧ ∅ ∈ p ∧ ∀ β, β ∈ p → ∃ η, η ∈ a ∧ η ∈ p ∧ β ∈ η := mem_sep

/-- In an ordinal of uncountable cofinality, the limit points of a cofinal subset form a closed
unbounded set. -/
theorem UncountableCof.isClubIn_limPts {a δ : V} (hδ : UncountableCof δ) (ha : a ⊆ δ)
    (hcof : ∀ α, α ∈ δ → ∃ β, β ∈ a ∧ α ∈ β) : IsClubIn (limPts a δ) δ := by
  obtain ⟨hO, -, hb⟩ := hδ
  refine ⟨fun p hp => (mem_limPts.1 hp).1, fun α hα => ?_, fun α hα h0 h => ?_⟩
  · -- iterate a function that chooses larger elements of `a`
    obtain ⟨g, -, hg⟩ := exists_fn (R := fun α β => β ∈ a ∧ α ∈ β) δ hcof
    let c : V → V := natRec α fun _ y => app g y
    have hcd : DT fun x : Fin 1 → V => c (x 0) := by
      change DT fun x : Fin 1 → V => natRec α (fun _ y => app g y) (x 0); prove_def
    have hc : ∀ n, n ∈ (omega : V) → c (succ n) = app g (c n) := fun n hn =>
      natRec_succ (by prove_def) hn
    have hcδ : ∀ n, n ∈ (omega : V) → c n ∈ δ := fun n hn => by
      refine omega_induction (P := fun n => c n ∈ δ) (by prove_def) ?_ (fun n hn ih => ?_) hn
      · change natRec α (fun _ y => app g y) ∅ ∈ δ
        rwa [natRec_empty (by prove_def)]
      · rw [hc n hn]; exact ha _ (hg _ ih).1
    have hmem : ∀ η : V, η ∈ repl omega c ↔ ∃ n, n ∈ (omega : V) ∧ η = c n := fun η => mem_repl hcd
    have hsub : repl omega c ⊆ δ := fun η hη => by
      obtain ⟨n, hn, rfl⟩ := (hmem η).1 hη; exact hcδ n hn
    obtain ⟨β, hβ, h1⟩ := hb (repl omega c) hsub (repl_leC _ hcd)
    obtain ⟨hpO, h2, h3⟩ := lst_spec (P := fun p => ∀ η : V, η ∈ repl omega c → η ∈ p)
      (hO.mem hβ) h1
    generalize lst (fun p : V => ∀ η : V, η ∈ repl omega c → η ∈ p) = p at hpO h2 h3
    have hpδ : p ∈ δ := by
      rcases hpO.trichotomy hO with h4 | h4 | h4
      · exact h4
      · exact absurd h1 (h3 β (h4 ▸ hβ))
      · exact absurd hsub (h3 δ h4)
    have hαp : α ∈ p := h2 α ((hmem α).2 ⟨∅, empty_mem_omega, (natRec_empty (by prove_def)).symm⟩)
    refine ⟨p, mem_limPts.2 ⟨hpδ, isOrd_empty.mem_of_subset_of_mem hpO
      (fun z hz => (notMem_empty z hz).elim) hαp, fun γ hγ => ?_⟩, hαp⟩
    have h4 := h3 γ hγ
    push Not at h4
    obtain ⟨η, hη, h5⟩ := h4
    obtain ⟨n, hn, rfl⟩ := (hmem η).1 hη
    obtain ⟨h6, h7⟩ := hg _ (hcδ n hn)
    rw [← hc n hn] at h6 h7
    refine ⟨c (succ n), h6, h2 _ ((hmem _).2 ⟨_, succ_mem_omega hn, rfl⟩), ?_⟩
    have h8 := ((hO.mem (hcδ n hn)).not_mem_iff (hpO.mem hγ)).1 h5
    exact (hpO.mem hγ).mem_of_subset_of_mem (hO.mem (ha _ h6)) h8 h7
  · refine mem_limPts.2 ⟨hα, h0, fun β hβ => ?_⟩
    obtain ⟨p, hp, hpα, hβp⟩ := h β hβ
    obtain ⟨η, h1, h2, h3⟩ := (mem_limPts.1 hp).2.2 β hβp
    exact ⟨η, h1, (hO.mem hα).trans h2 hpα, h3⟩

/-- Disjoint stationary subsets of an ordinal `δ` of uncountable cofinality are at most as many as
the elements of a cofinal subset `a` of `δ`: the least limit point of `a` in the set `S_ξ`
determines `ξ`, and the least element of `a` above a limit point determines the limit point. -/
theorem UncountableCof.leC_of_stationary {T a δ : V} {S : V → V} (hδ : UncountableCof δ)
    (ha : a ⊆ δ) (hcof : ∀ α, α ∈ δ → ∃ β, β ∈ a ∧ α ∈ β)
    (hT : ∀ ξ, ξ ∈ T → IsStationary (S ξ) δ)
    (hd : ∀ ξ, ξ ∈ T → ∀ η, η ∈ T → ∀ α, α ∈ S ξ → α ∈ S η → ξ = η)
    (hS : DT fun c : Fin 1 → V => S (c 0) := by prove_def) : T ≼ᶜ a := by
  have hE := hδ.isClubIn_limPts ha hcof
  have hO := hδ.1
  have hSd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => S (f c) := fun hf =>
    hS.subst (t := fun _ => _) fun _ => hf
  let p : V → V := fun ξ => lst fun p => p ∈ S ξ ∧ p ∈ limPts a δ
  let b : V → V := fun q => lst fun b => b ∈ a ∧ q ⊆ b
  have hp : ∀ ξ, ξ ∈ T → p ξ ∈ S ξ ∧ p ξ ∈ limPts a δ := fun ξ hξ => by
    obtain ⟨q, h1, h2⟩ := hT ξ hξ _ hE
    exact (lst_spec (P := fun p => p ∈ S ξ ∧ p ∈ limPts a δ) (hO.mem (hE.1 q h2)) ⟨h1, h2⟩).2.1
  have hb : ∀ q, q ∈ limPts a δ → (b q ∈ a ∧ q ⊆ b q) ∧ ∀ c, c ∈ b q → ¬ (c ∈ a ∧ q ⊆ c) :=
    fun q hq => by
      obtain ⟨c, h1, h2⟩ := hcof q (hE.1 q hq)
      have h3 := hO.mem (ha c h1)
      exact (lst_spec (P := fun b => b ∈ a ∧ q ⊆ b) h3 ⟨h1, h3.1 q h2⟩).2
  have hlt : ∀ q r, q ∈ limPts a δ → r ∈ limPts a δ → q ∈ r → b q ≠ b r :=
    fun q r hq hr hqr h => by
      obtain ⟨η, h1, h2, h3⟩ := (mem_limPts.1 hr).2.2 q hqr
      have h4 : η ∈ b q := h ▸ (hb r hr).1.2 _ h2
      exact (hb q hq).2 η h4 ⟨h1, (hO.mem (ha η h1)).1 q h3⟩
  refine leC_of (F := fun ξ => b (p ξ)) (fun ξ hξ => (hb _ (hp ξ hξ).2).1.1)
    (fun ξ η hξ hη h => ?_) (by change DT fun c => lst _; prove_def)
  have h1 := hp ξ hξ
  have h2 := hp η hη
  rcases (hO.mem (hE.1 _ h1.2)).trichotomy (hO.mem (hE.1 _ h2.2)) with h3 | h3 | h3
  · exact absurd h (hlt _ _ h1.2 h2.2 h3)
  · exact hd ξ hξ η hη _ h1.1 (h3 ▸ h2.1)
  · exact absurd h.symm (hlt _ _ h2.2 h1.2 h3)

/-- `D` is an `ω`-club in `δ`: it is an unbounded subset of `δ`, and it contains every `α < δ` of
cofinality `ω` in which it is unbounded. -/
def IsOmegaClub (D δ : V) : Prop :=
  D ⊆ δ ∧ (∀ α, α ∈ δ → ∃ β, β ∈ D ∧ α ∈ β) ∧
    ∀ α, α ∈ cofOmega δ → (∀ β, β ∈ α → ∃ η, η ∈ D ∧ η ∈ α ∧ β ∈ η) → α ∈ D

/-- A stationary subset of `δ ∩ cof(ω)` meets every `ω`-club. -/
theorem IsOmegaClub.exists_mem {D δ S : V} (hD : IsOmegaClub D δ) (hδ : UncountableCof δ)
    (hS : IsStationary S δ) (hSc : S ⊆ cofOmega δ) : ∃ α, α ∈ D ∧ α ∈ S := by
  obtain ⟨α, h1, h2⟩ := hS _ (hδ.isClubIn_limPts hD.1 hD.2.1)
  exact ⟨α, hD.2.2 α (hSc α h1) (mem_limPts.1 h2).2.2, h1⟩

end SetModel
