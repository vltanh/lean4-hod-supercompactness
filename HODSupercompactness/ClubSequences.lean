module

public import SetModel.SetTheory.Club
public import SetModel.Determinacy.PartitionCardinals
public import SetModel.Forcing.SmallForcing

/-!
# Disjoint clubs for nowhere stationary sets

Section 4 of the paper. A set `A` of regular cardinals below `δ` is nowhere stationary if `A ∩ μ` is
not stationary in `μ`, for every regular cardinal `μ ≤ δ`. For such a set there are pairwise
disjoint clubs `C_α ⊆ α`, `α ∈ A`, whose union is stationary in a regular cardinal `μ` only if
`C_α ∩ μ` is a club in `μ` for some `α`.

The proof is the paper's induction on `δ`, run over all ordinals `δ` (`exists_isClubSeq`), since the
limit step applies the statement to ordinals that need not be regular.

Departure from the paper: the regular elements of the clubs that the two steps choose are limit
points of these clubs, and in the limit step the clubs for the elements of `A` between two points
`κ < κ'` of the dividing club start above `succ κ`, not at `κ`.

* `exists_club_disjoint`: a limit ordinal `δ` has a club `K` that is disjoint from `A` and whose
  regular elements are limit points of `K`.
* `IsClubSeq.succ_step`: if `θ ∈ A`, then `C_θ` is such a club in `θ`, and `C_α` is the part of
  `D_α` above `sup (C_θ ∩ α)`, for a sequence `D` for `A ∩ θ`.
* `IsClubSeq.limit_step`: if `δ` is a limit ordinal, then such a club in `δ` divides `A` into
  bounded parts, and the sequences for the parts are put together.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The set `A` is nowhere stationary up to `δ`. -/
def NowhereStat (δ A : V) : Prop := ∀ μ, IsReg μ → μ ⊆ δ → ¬ StatO μ (A ∩ μ)

/-! ### Clubs and limit points -/

section Clubs

variable {δ μ η γ A E K S : V} {n : ℕ}

/-- No natural number is a limit ordinal. -/
theorem IsLim.notMem_omega (hη : IsLim η) : η ∉ (omega : V) := fun h =>
  omega_induction (P := fun k => ¬ IsLim k) (by prove_def)
    (fun h => let ⟨β, hβ⟩ := h.2.1; notMem_empty β hβ)
    (fun k _ _ h => mem_irrefl _ (h.2.2 k (mem_succ.2 (.inr rfl)))) h hη

/-- A regular cardinal with a stationary subset is uncountable. -/
theorem StatO.smallCard (hμ : IsReg μ) (hS : StatO μ S) : SmallCard μ := by
  rcases hμ.1.1.trichotomy isOrd_omega with h | rfl | h
  · exact (hμ.1.notMem_omega h).elim
  · obtain ⟨α, -, hα, h0, h1⟩ := hS (lam omega fun k => succ k) ((isFn_lam _).isFunc fun k hk => by
      rw [app_lam hk]; exact succ_mem_omega hk)
    refine (IsLim.notMem_omega ⟨isOrd_omega.mem hα, h0, fun β hβ => ?_⟩ hα).elim
    have h2 := h1 β hβ
    rwa [app_lam (isOrd_omega.trans hβ hα)] at h2
  · exact hμ.smallCard h

/-- A stationary set meets every club. -/
theorem StatO.exists_mem_club (hμ : IsOrd μ) (hS : StatO μ S) (hK : IsClub μ K) :
    ∃ ξ, ξ ∈ S ∧ ξ ∈ K := by
  let N : V → V := fun β => lst fun κ => κ ∈ K ∧ β ∈ κ
  have hN : ∀ β, β ∈ μ → N β ∈ K ∧ β ∈ N β := fun β hβ => by
    obtain ⟨κ, hκ, h⟩ := hK.2.1 β hβ
    exact (lst_spec (P := fun κ => κ ∈ K ∧ β ∈ κ) (hμ.mem (hK.1 κ hκ)) ⟨hκ, h⟩).2.1
  obtain ⟨α, hα, hαμ, h0, h1⟩ := hS (lam μ N) ((isFn_lam _).isFunc fun β hβ => by
    rw [app_lam hβ]; exact hK.1 _ (hN β hβ).1)
  refine ⟨α, hα, hK.2.2 α hαμ h0 fun β hβ => ?_⟩
  have hβμ := hμ.trans hβ hαμ
  have h2 := h1 β hβ
  rw [app_lam hβμ] at h2
  exact ⟨_, (hN β hβμ).1, h2, (hN β hβμ).2⟩

/-- `η` is a limit point of `E`. -/
def IsLimPt (E η : V) : Prop := (∃ β, β ∈ η) ∧ ∀ β, β ∈ η → ∃ ξ, ξ ∈ E ∧ ξ ∈ η ∧ β ∈ ξ

omit [IsZFC V] in
@[defn] protected theorem DP.isLimPt {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsLimPt (f c) (g c) := by unfold SetModel.IsLimPt; prove_def

/-- A club `K` in `δ` is either a club in `μ ≤ δ` or bounded in `μ`. -/
theorem IsClub.inter_or_bound (hδ : IsOrd δ) (hK : IsClub δ K) (hμ : IsOrd μ) (hμδ : μ ⊆ δ)
    (h0 : ∃ β, β ∈ μ) : (IsLimPt K μ ∧ IsClub μ (K ∩ μ)) ∨
      ∃ β₀, β₀ ∈ μ ∧ ∀ κ, κ ∈ K → κ ∈ μ → κ ⊆ β₀ := by
  by_cases h : ∀ β, β ∈ μ → ∃ ξ, ξ ∈ K ∧ ξ ∈ μ ∧ β ∈ ξ
  · refine .inl ⟨⟨h0, h⟩, fun κ hκ => (mem_inter.1 hκ).2, fun β hβ => ?_, fun α hα h1 h2 => ?_⟩
    · obtain ⟨ξ, h1, h2, h3⟩ := h β hβ
      exact ⟨ξ, mem_inter.2 ⟨h1, h2⟩, h3⟩
    · refine mem_inter.2 ⟨hK.2.2 α (hμδ α hα) h1 fun β hβ => ?_, hα⟩
      obtain ⟨ξ, h3, h4⟩ := h2 β hβ
      exact ⟨ξ, (mem_inter.1 h3).1, h4⟩
  · push Not at h
    obtain ⟨β₀, hβ₀, h⟩ := h
    exact .inr ⟨β₀, hβ₀, fun κ hκ hκμ => ((hμ.mem hβ₀).not_mem_iff (hδ.mem (hK.1 κ hκ))).1
      (h κ hκ hκμ)⟩

/-- The points of a club above a bounded set of ordinals form a club. -/
theorem IsClub.above (hμ : IsOrd μ) (hK : IsClub μ K) {B β₀ : V} (hβ₀ : β₀ ∈ μ)
    (hB : ∀ κ, κ ∈ B → κ ∈ μ ∧ κ ⊆ β₀) : IsClub μ (sep K fun ξ => ∀ κ, κ ∈ B → κ ∈ ξ) := by
  have hm : ∀ ξ, ξ ∈ sep K (fun ξ => ∀ κ, κ ∈ B → κ ∈ ξ) ↔ ξ ∈ K ∧ ∀ κ, κ ∈ B → κ ∈ ξ :=
    fun ξ => mem_sep
  refine ⟨fun ξ hξ => hK.1 ξ ((hm ξ).1 hξ).1, fun β hβ => ?_, fun α hα h0 h => ?_⟩
  · obtain ⟨ξ, hξ, h1⟩ := hK.2.1 _ (hμ.union_mem hβ hβ₀)
    have hξO := hμ.mem (hK.1 ξ hξ)
    exact ⟨ξ, (hm ξ).2 ⟨hξ, fun κ hκ => (hμ.mem (hB κ hκ).1).mem_of_subset_of_mem hξO
      (fun z hz => mem_union.2 (.inr ((hB κ hκ).2 z hz))) h1⟩,
      (hμ.mem hβ).mem_of_subset_of_mem hξO (fun z hz => mem_union.2 (.inl hz)) h1⟩
  · refine (hm α).2 ⟨hK.2.2 α hα h0 fun β hβ => ?_, fun κ hκ => ?_⟩
    · obtain ⟨ξ, h1, h2⟩ := h β hβ
      exact ⟨ξ, ((hm ξ).1 h1).1, h2⟩
    · obtain ⟨β, hβ⟩ := h0
      obtain ⟨ξ, h1, h2, -⟩ := h β hβ
      exact (hμ.mem hα).trans (((hm ξ).1 h1).2 κ hκ) h2

/-- The limit points of `E` below `δ`, and the successors of the elements of `E`. -/
noncomputable def limClub (δ E : V) : V := sep δ fun η => (∃ ξ, ξ ∈ E ∧ η = succ ξ) ∨ IsLimPt E η

/-- Membership in `limClub δ E`. -/
theorem mem_limClub : η ∈ limClub δ E ↔ η ∈ δ ∧ ((∃ ξ, ξ ∈ E ∧ η = succ ξ) ∨ IsLimPt E η) := by
  rw [limClub, mem_sep]

/-- If `E` is unbounded in the limit ordinal `δ`, then `limClub δ E` is a club in `δ`. -/
theorem isClub_limClub (hδ : IsLim δ) (hE : E ⊆ δ) (hu : ∀ β, β ∈ δ → ∃ ξ, ξ ∈ E ∧ β ∈ ξ) :
    IsClub δ (limClub δ E) := by
  refine ⟨fun η hη => (mem_limClub.1 hη).1, fun β hβ => ?_, fun η hη h0 h =>
    mem_limClub.2 ⟨hη, .inr ⟨h0, fun β hβ => ?_⟩⟩⟩
  · obtain ⟨ξ, hξ, h⟩ := hu β hβ
    exact ⟨succ ξ, mem_limClub.2 ⟨hδ.2.2 ξ (hE ξ hξ), .inl ⟨ξ, hξ, rfl⟩⟩, mem_succ.2 (.inl h)⟩
  · have hO := hδ.1.mem hη
    obtain ⟨x, -, hx, hβx⟩ := h β hβ
    obtain ⟨y, hy, hyη, hxy⟩ := h x hx
    rcases (mem_limClub.1 hy).2 with ⟨ξ, hξ, rfl⟩ | h1
    · refine ⟨ξ, hξ, hO.trans (mem_succ.2 (.inr rfl)) hyη, ?_⟩
      rcases mem_succ.1 hxy with h2 | rfl
      · exact (hδ.1.mem (hE ξ hξ)).trans hβx h2
      · exact hβx
    · obtain ⟨ξ, hξ, hξy, h2⟩ := h1.2 x hxy
      exact ⟨ξ, hξ, hO.trans hξy hyη, (hδ.1.mem (hE ξ hξ)).trans hβx h2⟩

/-- A limit ordinal in `limClub δ E` is a limit point of `E` and of `limClub δ E`. -/
theorem isLimPt_of_mem_limClub (hδ : IsOrd δ) (hη : IsLim η) (h : η ∈ limClub δ E) :
    IsLimPt E η ∧ IsLimPt (limClub δ E) η := by
  obtain ⟨hηδ, ⟨ξ, -, rfl⟩ | h⟩ := mem_limClub.1 h
  · exact (mem_irrefl _ (hη.2.2 ξ (mem_succ.2 (.inr rfl)))).elim
  · refine ⟨h, h.1, fun β hβ => ?_⟩
    obtain ⟨ξ, hξ, hξη, h1⟩ := h.2 β hβ
    have h2 := hη.2.2 ξ hξη
    exact ⟨succ ξ, mem_limClub.2 ⟨hδ.trans h2 hηδ, .inl ⟨ξ, hξ, rfl⟩⟩, h2, mem_succ.2 (.inl h1)⟩

/-- Let `A` be a set of regular cardinals that is not stationary in the limit ordinal `δ`, if `δ` is
regular. There is a club in `δ` above `γ ∈ δ` that is disjoint from `A` and whose regular elements
are limit points of it. If `δ` is singular, it consists of the limit points and the successors of a
cofinal set that is smaller than all its elements. -/
theorem exists_club_disjoint (hδ : IsLim δ) (hγ : γ ∈ δ) (hreg : ∀ α, α ∈ A → IsReg α)
    (hns : IsReg δ → ¬ StatO δ (A ∩ δ)) : ∃ K, IsClub δ K ∧ (∀ κ, κ ∈ K → κ ∉ A ∧ γ ∈ κ) ∧
      ∀ κ, κ ∈ K → IsReg κ → IsLimPt K κ := by
  classical
  have hO := hδ.1
  suffices h : ∃ E, E ⊆ δ ∧ (∀ β, β ∈ δ → ∃ ξ, ξ ∈ E ∧ β ∈ ξ) ∧ (∀ ξ, ξ ∈ E → γ ∈ ξ) ∧
      ∀ η, η ∈ δ → IsReg η → IsLimPt E η → η ∉ A by
    obtain ⟨E, hE, hu, hγE, h⟩ := h
    refine ⟨limClub δ E, isClub_limClub hδ hE hu, fun κ hκ => ⟨fun hκA => ?_, ?_⟩,
      fun κ hκ hr => (isLimPt_of_mem_limClub hO hr.1 hκ).2⟩
    · have hr := hreg κ hκA
      exact h κ (mem_limClub.1 hκ).1 hr (isLimPt_of_mem_limClub hO hr.1 hκ).1 hκA
    · obtain ⟨hκδ, ⟨ξ, hξ, rfl⟩ | ⟨⟨β, hβ⟩, h1⟩⟩ := mem_limClub.1 hκ
      · exact mem_succ.2 (.inl (hγE ξ hξ))
      · obtain ⟨ξ, hξ, hξκ, -⟩ := h1 β hβ
        exact (hO.mem hκδ).trans (hγE ξ hξ) hξκ
  by_cases hr : IsReg δ
  · by_cases hω : omega ∈ δ
    · -- closure points of a function without closure points in `A`
      have hs := hr.smallCard hω
      have h := hns hr
      unfold StatO at h
      push Not at h
      obtain ⟨f, hf, h⟩ := h
      have hm : ∀ ξ, ξ ∈ sep δ (fun ξ => γ ∈ ξ ∧ ∀ β, β ∈ ξ → app f β ∈ ξ) ↔
        ξ ∈ δ ∧ γ ∈ ξ ∧ ∀ β, β ∈ ξ → app f β ∈ ξ := fun ξ => mem_sep
      refine ⟨_, fun ξ hξ => ((hm ξ).1 hξ).1, fun β hβ => ?_, fun ξ hξ => ((hm ξ).1 hξ).2.1,
        fun η hη _ h1 hηA => ?_⟩
      · obtain ⟨ξ, h1, hξ, -, h2⟩ := (statO_cof hs).tail hs (hO.union_mem hβ hγ) f hf
        have h3 := ((mem_sep).1 h1).2
        have hξO := hO.mem hξ
        exact ⟨ξ, (hm ξ).2 ⟨hξ, (hO.mem hγ).mem_of_subset_of_mem hξO
          (fun z hz => mem_union.2 (.inr hz)) h3, h2⟩,
          (hO.mem hβ).mem_of_subset_of_mem hξO (fun z hz => mem_union.2 (.inl hz)) h3⟩
      · obtain ⟨β, hβ, h2⟩ := h η (mem_inter.2 ⟨hηA, hη⟩) hη h1.1
        obtain ⟨ξ, hξ, hξη, h3⟩ := h1.2 β hβ
        exact h2 ((hO.mem hη).trans (((hm ξ).1 hξ).2.2 β h3) hξη)
    · -- there are no regular cardinals below `ω`
      have hm : ∀ ξ, ξ ∈ sep δ (fun ξ => γ ∈ ξ) ↔ ξ ∈ δ ∧ γ ∈ ξ := fun ξ => mem_sep
      refine ⟨_, fun ξ hξ => ((hm ξ).1 hξ).1, fun β hβ => ?_, fun ξ hξ => ((hm ξ).1 hξ).2,
        fun η hη h1 _ _ => h1.1.notMem_omega ((isOrd_omega.not_mem_iff hO).1 hω η hη)⟩
      have h1 := hO.union_mem hβ hγ
      have h2 := (hO.mem h1).succ
      exact ⟨succ (β ∪ γ), (hm _).2 ⟨hδ.2.2 _ h1, (hO.mem hγ).mem_of_subset_of_mem h2
        (fun z hz => mem_union.2 (.inr hz)) (mem_succ.2 (.inr rfl))⟩,
        (hO.mem hβ).mem_of_subset_of_mem h2 (fun z hz => mem_union.2 (.inl hz))
          (mem_succ.2 (.inr rfl))⟩
  · -- a cofinal function on an ordinal `ν` below `δ`, and its values above `ν`
    have h : ∃ ν, ν ∈ δ ∧ ∃ f, IsFunc f ν δ ∧ ∀ β, β ∈ δ → ∃ ζ, ζ ∈ ν ∧ app f ζ ∉ β := by
      by_contra hcon
      push Not at hcon
      exact hr ⟨hδ, hcon⟩
    obtain ⟨ν, hν, f, hf, h⟩ := h
    have hm : ∀ ξ, ξ ∈ sep δ (fun ξ => γ ∈ ξ ∧ ν ∈ ξ ∧ ∃ ζ, ζ ∈ ν ∧ ξ = app f ζ) ↔
      ξ ∈ δ ∧ γ ∈ ξ ∧ ν ∈ ξ ∧ ∃ ζ, ζ ∈ ν ∧ ξ = app f ζ := fun ξ => mem_sep
    refine ⟨_, fun ξ hξ => ((hm ξ).1 hξ).1, fun β hβ => ?_, fun ξ hξ => ((hm ξ).1 hξ).2.1,
      fun η hη hηr h1 _ => ?_⟩
    · have h1 := hO.union_mem (hO.union_mem hβ hγ) hν
      obtain ⟨ζ, hζ, h2⟩ := h _ (hδ.2.2 _ h1)
      have h3 := hf.app_mem hζ
      have h4 := hO.mem h3
      have h5 : β ∪ γ ∪ ν ∈ app f ζ :=
        (h4.not_mem_iff (hO.mem h1).succ).1 h2 _ (mem_succ.2 (.inr rfl))
      have h6 : ∀ {x}, x ∈ δ → x ⊆ β ∪ γ ∪ ν → x ∈ app f ζ := fun hx hs =>
        (hO.mem hx).mem_of_subset_of_mem h4 hs h5
      exact ⟨app f ζ, (hm _).2 ⟨h3, h6 hγ fun z hz => mem_union.2 (.inl (mem_union.2 (.inr hz))),
        h6 hν fun z hz => mem_union.2 (.inr hz), ζ, hζ, rfl⟩,
        h6 hβ fun z hz => mem_union.2 (.inl (mem_union.2 (.inl hz)))⟩
    · have hηO := hO.mem hη
      obtain ⟨β, hβ⟩ := h1.1
      obtain ⟨ξ, hξ, hξη, -⟩ := h1.2 β hβ
      have hνη := hηO.trans ((hm ξ).1 hξ).2.2.1 hξη
      obtain ⟨b, hb, h2⟩ := hηr.2 ν hνη (lam ν fun ζ => if app f ζ ∈ η then app f ζ else β)
        ((isFn_lam _).isFunc fun ζ hζ => by
          rw [app_lam hζ]; split_ifs with h3
          exacts [h3, hβ])
      obtain ⟨ξ', hξ', hξη', h3⟩ := h1.2 b hb
      obtain ⟨-, -, -, ζ, hζ, rfl⟩ := (hm ξ').1 hξ'
      have h4 := h2 ζ hζ
      rw [app_lam hζ, ite_eq_left hξη'] at h4
      exact mem_asymm h3 h4

end Clubs

/-! ### Sequences of disjoint clubs -/

section Sequences

variable {δ γ A C : V} {n : ℕ}

@[defn] protected theorem DP.nowhereStat {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => NowhereStat (f c) (g c) := by unfold SetModel.NowhereStat; prove_def

/-- The function `C` on `A` is a sequence of clubs `C_α ⊆ α` with no points below `γ` and with
pairwise disjoint sets `C_α ∪ {α}`. For every regular cardinal `μ ≤ δ` the union of the `C_α` is not
stationary in `μ` or some `C_α` is a club in `μ`, and every `C_α` with `μ ∈ C_α` is a club in
`μ`. -/
def IsClubSeq (δ γ A C : V) : Prop :=
  IsFunc C A (power δ) ∧
    (∀ α, α ∈ A → IsClub α (app C α) ∧ ∀ ξ, ξ ∈ app C α → γ ⊆ ξ) ∧
    (∀ α β, α ∈ A → β ∈ A → α ≠ β →
      ∀ ξ, ξ ∈ app C α ∪ upair α α → ξ ∉ app C β ∪ upair β β) ∧
    ∀ μ, IsReg μ → μ ⊆ δ →
      (¬ StatO μ (bigU A (app C) ∩ μ) ∨ ∃ α, α ∈ A ∧ IsClub μ (app C α ∩ μ)) ∧
      ∀ α, α ∈ A → μ ∈ app C α → IsClub μ (app C α ∩ μ)

@[defn] protected theorem DP.isClubSeq {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) : DP fun c => IsClubSeq (f c) (g c) (h c) (k c) := by
  unfold SetModel.IsClubSeq; prove_def

/-- The sets `C_α ∪ {α}` and `C_β` are disjoint for `α ≠ β`. -/
theorem IsClubSeq.notMem (h : IsClubSeq δ γ A C) {α β ξ : V} (hα : α ∈ A) (hβ : β ∈ A)
    (hne : α ≠ β) (hξ : ξ ∈ app C α ∨ ξ = α) : ξ ∉ app C β := fun h1 =>
  h.2.2.1 α β hα hβ hne ξ (mem_union.2 (hξ.imp id fun h => mem_upair.2 (.inl h)))
    (mem_union.2 (.inl h1))

/-- A definable family of clubs with the properties of `IsClubSeq` gives such a sequence. -/
theorem isClubSeq_lam (hδ : IsOrd δ) (hA : A ⊆ δ) {F : V → V}
    (hF : DT fun c : Fin 1 → V => F (c 0)) (h1 : ∀ α, α ∈ A → IsClub α (F α))
    (h2 : ∀ α, α ∈ A → ∀ ξ, ξ ∈ F α → γ ⊆ ξ)
    (h3 : ∀ α β, α ∈ A → β ∈ A → α ∈ β → ∀ ξ, ξ ∈ F α ∨ ξ = α → ξ ∉ F β)
    (h4 : ∀ μ, IsReg μ → μ ⊆ δ → StatO μ (bigU A F ∩ μ) → ∃ α, α ∈ A ∧ IsClub μ (F α ∩ μ))
    (h5 : ∀ μ, IsReg μ → μ ⊆ δ → ∀ α, α ∈ A → μ ∈ F α → IsClub μ (F α ∩ μ)) :
    IsClubSeq δ γ A (lam A F) := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  have ha : ∀ α, α ∈ A → app (lam A F) α = F α := fun α hα => app_lam hα
  have hU : bigU A (app (lam A F)) = bigU A F := bigU_congr ha
  -- the elements of `F α ∪ {α}` are below every `β ∈ A` above `α`
  have h6 : ∀ α β, α ∈ A → β ∈ A → α ∈ β → ∀ ξ, ξ ∈ F α ∨ ξ = α → ξ ∈ β := fun α β hα hβ hαβ ξ hξ =>
    hξ.elim (fun h => (hδ.mem (hA β hβ)).trans ((h1 α hα).1 ξ h) hαβ) fun h => h ▸ hαβ
  have h7 : ∀ α β, α ∈ A → β ∈ A → α ∈ β → ∀ ξ, ξ ∈ F α ∨ ξ = α → ¬ (ξ ∈ F β ∨ ξ = β) :=
    fun α β hα hβ hαβ ξ hξ h => h.elim (h3 α β hα hβ hαβ ξ hξ) fun h =>
      mem_irrefl β (h ▸ h6 α β hα hβ hαβ ξ hξ)
  refine ⟨(isFn_lam A).isFunc fun α hα => ?_, fun α hα => ?_, fun α β hα hβ hne ξ hξ hξ' => ?_,
    fun μ hμ hμδ => ⟨?_, fun α hα h => ?_⟩⟩
  · rw [ha α hα]
    exact mem_power.2 fun ξ hξ => hδ.trans ((h1 α hα).1 ξ hξ) (hA α hα)
  · rw [ha α hα]
    exact ⟨h1 α hα, h2 α hα⟩
  · rw [mem_union, mem_upair, or_self, ha α hα] at hξ
    rw [mem_union, mem_upair, or_self, ha β hβ] at hξ'
    rcases (hδ.mem (hA α hα)).trichotomy (hδ.mem (hA β hβ)) with h | h | h
    · exact h7 α β hα hβ h ξ hξ hξ'
    · exact hne h
    · exact h7 β α hβ hα h ξ hξ' hξ
  · rw [hU]
    by_cases h : StatO μ (bigU A F ∩ μ)
    · obtain ⟨α, hα, h⟩ := h4 μ hμ hμδ h
      exact .inr ⟨α, hα, by rwa [ha α hα]⟩
    · exact .inl h
  · rw [ha α hα] at h ⊢
    exact h5 μ hμ hμδ α hα h

/-- The successor step, for the cardinal `θ ∈ A`. The club `C_θ` is disjoint from `A`, and the
points of the other clubs `D_α` that are not above `C_θ ∩ α` are removed. -/
theorem IsClubSeq.succ_step {θ : V} (hθ : IsReg θ) (hθA : θ ∈ A) (hA : A ⊆ succ θ)
    (hreg : ∀ α, α ∈ A → IsReg α) (hns : ¬ StatO θ (A ∩ θ)) (hγA : ∀ α, α ∈ A → γ ∈ α) {D : V}
    (hD : IsClubSeq θ γ (A ∩ θ) D) : ∃ C, IsClubSeq (succ θ) γ A C := by
  classical
  have hO := hθ.1.1
  obtain ⟨K, hK, hKA, hKr⟩ := exists_club_disjoint hθ.1 (hγA θ hθA) hreg fun _ => hns
  have hAθ : ∀ α, α ∈ A → α ≠ θ → α ∈ A ∩ θ := fun α hα hne =>
    mem_inter.2 ⟨hα, (mem_succ.1 (hA α hα)).resolve_right hne⟩
  let F : V → V := fun α =>
    if α = θ then K else sep (app D α) fun ξ => ∀ κ, κ ∈ K ∩ α → κ ∈ ξ
  have hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def
  have hFθ : F θ = K := ite_eq_left rfl
  have hFm : ∀ α ξ, α ∈ A ∩ θ → (ξ ∈ F α ↔ ξ ∈ app D α ∧ ∀ κ, κ ∈ K ∩ α → κ ∈ ξ) :=
    fun α ξ hα => by
      have hne : α ≠ θ := fun h => mem_irrefl θ (h ▸ (mem_inter.1 hα).2)
      rw [show F α = sep (app D α) fun ξ => ∀ κ, κ ∈ K ∩ α → κ ∈ ξ from ite_eq_right hne, mem_sep]
  -- `F α` is a club in `μ` if `D α` is, and `K ∩ α` is a bounded subset of `μ`
  have key : ∀ α μ β₀, α ∈ A ∩ θ → IsOrd μ → IsClub μ (app D α ∩ μ) → β₀ ∈ μ →
      (∀ κ, κ ∈ K ∩ α → κ ∈ μ ∧ κ ⊆ β₀) → IsClub μ (F α ∩ μ) := fun α μ β₀ hα hμ h1 h2 h3 => by
    rw [show F α ∩ μ = sep (app D α ∩ μ) fun ξ => ∀ κ, κ ∈ K ∩ α → κ ∈ ξ from ext fun ξ => by
      rw [mem_inter, hFm α ξ hα, mem_sep, mem_inter, and_right_comm]]
    exact h1.above hμ h2 h3
  have hinter : ∀ {α X : V}, X ⊆ α → X ∩ α = X := fun h => ext fun z => by
    rw [mem_inter]; exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, h z h1⟩⟩
  have h1 : ∀ α, α ∈ A → IsClub α (F α) := fun α hα => by
    by_cases hne : α = θ
    · rw [hne, hFθ]; exact hK
    · have hα' := hAθ α hα hne
      have hαθ := (mem_inter.1 hα').2
      have hαO := hO.mem hαθ
      have h2 := (hD.2.1 α hα').1
      have h3 : F α ⊆ α := fun ξ hξ => h2.1 ξ ((hFm α ξ hα').1 hξ).1
      rcases hK.inter_or_bound hO hαO (hO.1 α hαθ) (hreg α hα).1.2.1 with ⟨h4, -⟩ | ⟨β₀, hβ₀, h4⟩
      · exact ((hKA α (hK.2.2 α hαθ h4.1 h4.2)).1 hα).elim
      · rw [← hinter h3]
        exact key α α β₀ hα' hαO (by rwa [hinter h2.1]) hβ₀ fun κ hκ =>
          ⟨(mem_inter.1 hκ).2, h4 κ (mem_inter.1 hκ).1 (mem_inter.1 hκ).2⟩
  refine ⟨_, isClubSeq_lam hO.succ hA hF h1 (fun α hα ξ hξ => ?_) (fun α β hα hβ hαβ ξ hξ hξ' => ?_)
    (fun μ hμ hμδ hs => ?_) fun μ hμ hμδ α hα h => ?_⟩
  · by_cases hne : α = θ
    · rw [hne, hFθ] at hξ
      exact (hO.mem (hK.1 ξ hξ)).1 γ (hKA ξ hξ).2
    · have hα' := hAθ α hα hne
      exact (hD.2.1 α hα').2 ξ ((hFm α ξ hα').1 hξ).1
  · have hα' : α ∈ A ∩ θ := hAθ α hα fun h => by
      rcases mem_succ.1 (hA β hβ) with h2 | h2
      · exact mem_asymm hαβ (h ▸ h2)
      · exact mem_irrefl β (by rw [h, ← h2] at hαβ; exact hαβ)
    have hξD : ξ ∈ app D α ∨ ξ = α := hξ.imp (fun h => ((hFm α ξ hα').1 h).1) id
    by_cases hne : β = θ
    · rw [hne, hFθ] at hξ'
      rcases hξ with h | rfl
      · exact mem_irrefl ξ (((hFm α ξ hα').1 h).2 ξ (mem_inter.2 ⟨hξ', (h1 α hα).1 ξ h⟩))
      · exact (hKA ξ hξ').1 hα
    · have hβ' := hAθ β hβ hne
      exact hD.notMem hα' hβ' (fun h => mem_irrefl β (h ▸ hαβ)) hξD ((hFm β ξ hβ').1 hξ').1
  · have hμO := hμ.1.1
    have hμθ : μ ⊆ θ := by
      rcases (hμO.subset_iff hO.succ).1 hμδ with h | h
      · exact (hμO.mem_succ_iff hO).1 h
      · exact (mem_irrefl μ (by
          have := hμ.1.2.2 θ (h ▸ mem_succ.2 (.inr rfl))
          rwa [← h] at this)).elim
    rcases hK.inter_or_bound hO hμO hμθ hμ.1.2.1 with ⟨-, h2⟩ | ⟨β₀, hβ₀, h2⟩
    · exact ⟨θ, hθA, by rwa [hFθ]⟩
    · -- the part of the union above `β₀` lies in the sets `F α` for `α ∈ A ∩ θ`
      have hμc := StatO.smallCard hμ hs
      have hs1 := hs.tail hμc hβ₀
      have h3 : ∀ ξ, ξ ∈ sep (bigU A F ∩ μ) (fun ξ => β₀ ∈ ξ) →
          ξ ∈ μ ∧ ∃ α, α ∈ A ∩ θ ∧ ξ ∈ F α := fun ξ hξ => by
        obtain ⟨h4, h5⟩ := (mem_sep).1 hξ
        obtain ⟨h4, h6⟩ := mem_inter.1 h4
        obtain ⟨α, hα, h7⟩ := (mem_bigU hF).1 h4
        refine ⟨h6, α, hAθ α hα fun h => ?_, h7⟩
        rw [h, hFθ] at h7
        exact mem_irrefl β₀ (h2 ξ h7 h6 β₀ h5)
      obtain ⟨α, hα, h4⟩ := ((hD.2.2.2 μ hμ hμθ).1.resolve_left fun h => h (hs1.mono fun ξ hξ => by
        obtain ⟨h4, α, hα, h5⟩ := h3 ξ hξ
        exact mem_inter.2 ⟨(mem_bigU).2 ⟨α, hα, ((hFm α ξ hα).1 h5).1⟩, h4⟩))
      -- a point of the union in the club `D α ∩ μ` is in `F α`, and `K ∩ α` is below it
      obtain ⟨ξ, hξ, hξD⟩ := hs1.exists_mem_club hμO h4
      obtain ⟨hξμ, β, hβ, h5⟩ := h3 ξ hξ
      obtain ⟨h6, h7⟩ := (hFm β ξ hβ).1 h5
      have h8 : β = α := by
        by_contra hne
        exact hD.notMem hβ hα hne (.inl h6) (mem_inter.1 hξD).1
      rw [h8] at h7
      exact ⟨α, (mem_inter.1 hα).1, key α μ ξ hα hμO h4 hξμ fun κ hκ =>
        ⟨hμO.trans (h7 κ hκ) hξμ, (hμO.mem hξμ).1 κ (h7 κ hκ)⟩⟩
  · have hμO := hμ.1.1
    by_cases hne : α = θ
    · rw [hne, hFθ] at h ⊢
      have hμθ := hK.1 μ h
      rcases hK.inter_or_bound hO hμO (hO.1 μ hμθ) hμ.1.2.1 with ⟨-, h2⟩ | ⟨β₀, hβ₀, h2⟩
      · exact h2
      · obtain ⟨ξ, h3, h4, h5⟩ := (hKr μ h hμ).2 β₀ hβ₀
        exact (mem_irrefl β₀ (h2 ξ h3 h4 β₀ h5)).elim
    · have hα' := hAθ α hα hne
      have hαθ := (mem_inter.1 hα').2
      obtain ⟨h2, h3⟩ := (hFm α μ hα').1 h
      have hμα := (h1 α hα).1 μ h
      have hμθ := hO.trans hμα hαθ
      rcases hK.inter_or_bound hO hμO (hO.1 μ hμθ) hμ.1.2.1 with ⟨h4, -⟩ | ⟨β₀, hβ₀, h4⟩
      · exact (mem_irrefl μ (h3 μ (mem_inter.2 ⟨hK.2.2 μ hμθ h4.1 h4.2, hμα⟩))).elim
      · exact key α μ β₀ hα' hμO ((hD.2.2.2 μ hμ (hO.1 μ hμθ)).2 α hα' h2) hβ₀ fun κ hκ =>
          ⟨h3 κ hκ, h4 κ (mem_inter.1 hκ).1 (h3 κ hκ)⟩

/-- The limit step. A club `K` in `δ` that is disjoint from `A` divides `A` into the sets `B_c` of
the `α ∈ A` between `sup (K ∩ c)` and `c`, for `c ∈ K`. -/
theorem IsClubSeq.limit_step (hδ : IsLim δ) (hγ : IsOrd γ) (hA : A ⊆ δ)
    (hreg : ∀ α, α ∈ A → IsReg α) (hns : NowhereStat δ A) (hγA : ∀ α, α ∈ A → γ ∈ α)
    (ih : ∀ c, c ∈ δ → ∀ γ B, IsOrd γ → B ⊆ c → (∀ α, α ∈ B → IsReg α) → NowhereStat c B →
      (∀ α, α ∈ B → γ ∈ α) → ∃ D, IsClubSeq c γ B D) : ∃ C, IsClubSeq δ γ A C := by
  have hO := hδ.1
  obtain ⟨β, hβ⟩ := hδ.2.1
  obtain ⟨K, hK, hKA, -⟩ := exists_club_disjoint hδ hβ hreg fun h => hns δ h (Subset.refl δ)
  have hKO : ∀ κ, κ ∈ K → IsOrd κ := fun κ hκ => hO.mem (hK.1 κ hκ)
  let B : V → V := fun c => sep A fun α => α ∈ c ∧ ∀ κ, κ ∈ K → κ ∈ c → κ ∈ α
  let l : V → V := fun c => γ ∪ bigU (K ∩ c) fun κ => succ κ
  have hB : ∀ c α, α ∈ B c ↔ α ∈ A ∧ α ∈ c ∧ ∀ κ, κ ∈ K → κ ∈ c → κ ∈ α := fun c α => mem_sep
  have hl : ∀ c ξ, ξ ∈ l c ↔ ξ ∈ γ ∨ ∃ κ, κ ∈ K ∩ c ∧ ξ ∈ succ κ := fun c ξ => by
    rw [← mem_bigU (F := fun κ => succ κ), ← mem_union]
  have hlK : ∀ c κ, κ ∈ K → κ ∈ c → κ ∈ l c := fun c κ h1 h2 =>
    (hl c κ).2 (.inr ⟨κ, mem_inter.2 ⟨h1, h2⟩, mem_succ.2 (.inr rfl)⟩)
  have hlO : ∀ c, IsOrd (l c) := fun c => isOrd_sUnion fun x hx => by
    rcases mem_upair.1 hx with rfl | rfl
    · exact hγ
    · refine isOrd_sUnion fun y hy => ?_
      obtain ⟨κ, hκ, rfl⟩ := (mem_repl).1 hy
      exact (hKO κ (mem_inter.1 hκ).1).succ
  have hlB : ∀ c α, α ∈ B c → l c ∈ α := fun c α hα => by
    obtain ⟨hαA, hαc, h1⟩ := (hB c α).1 hα
    have hαr := hreg α hαA
    have hαO := hαr.1.1
    rcases hK.inter_or_bound hO hαO (hO.1 α (hA α hαA)) hαr.1.2.1 with ⟨h2, -⟩ | ⟨β₀, hβ₀, h2⟩
    · exact ((hKA α (hK.2.2 α (hA α hαA) h2.1 h2.2)).1 hαA).elim
    · refine (hlO c).mem_of_subset_of_mem hαO (β := γ ∪ succ β₀) (fun ξ hξ => ?_)
        (hαO.union_mem (hγA α hαA) (hαr.1.2.2 β₀ hβ₀))
      rcases (hl c ξ).1 hξ with h3 | ⟨κ, hκ, h3⟩
      · exact mem_union.2 (.inl h3)
      · obtain ⟨hκK, hκc⟩ := mem_inter.1 hκ
        have h4 := h2 κ hκK (h1 κ hκK hκc)
        refine mem_union.2 (.inr ?_)
        rcases mem_succ.1 h3 with h3 | rfl
        · exact mem_succ.2 (.inl (h4 ξ h3))
        · exact ((hKO ξ hκK).mem_succ_iff (hαO.mem hβ₀)).2 h4
  -- the sequences for the sets `B c`
  obtain ⟨D, -, hD⟩ := exists_fn (R := fun c D => IsClubSeq c (l c) (B c) D) K fun c hc =>
    ih c (hK.1 c hc) (l c) (B c) (hlO c) (fun α hα => ((hB c α).1 hα).2.1)
      (fun α hα => hreg α ((hB c α).1 hα).1)
      (fun μ hμ hμc h => hns μ hμ (Subset.trans hμc (hO.1 c (hK.1 c hc))) (h.mono fun ξ hξ =>
        mem_inter.2 ⟨((hB c ξ).1 (mem_inter.1 hξ).1).1, (mem_inter.1 hξ).2⟩)) (hlB c)
  -- the least element of `K` above `α`
  let t : V → V := fun α => lst fun c => c ∈ K ∧ α ∈ c
  have ht : ∀ α, α ∈ A → t α ∈ K ∧ α ∈ B (t α) := fun α hα => by
    obtain ⟨c, hc, h1⟩ := hK.2.1 α (hA α hα)
    obtain ⟨-, ⟨h2, h3⟩, h4⟩ := lst_spec (P := fun c => c ∈ K ∧ α ∈ c) (hKO c hc) ⟨hc, h1⟩
    refine ⟨h2, (hB _ _).2 ⟨hα, h3, fun κ hκ h5 => ?_⟩⟩
    rcases (hKO κ hκ).trichotomy (hO.mem (hA α hα)) with h6 | rfl | h6
    · exact h6
    · exact ((hKA κ hκ).1 hα).elim
    · exact (h4 κ h5 ⟨hκ, h6⟩).elim
  let F : V → V := fun α => app (app D (t α)) α
  have hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def
  have h1 : ∀ α, α ∈ A → IsClub α (F α) := fun α hα =>
    ((hD _ (ht α hα).1).2.1 α (ht α hα).2).1
  have h2 : ∀ α, α ∈ A → ∀ ξ, ξ ∈ F α → l (t α) ⊆ ξ := fun α hα =>
    ((hD _ (ht α hα).1).2.1 α (ht α hα).2).2
  have hαt : ∀ α, α ∈ A → α ∈ t α := fun α hα => ((hB _ _).1 (ht α hα).2).2.1
  -- the points of `F α` are above the elements of `K` below `t α`
  have h3 : ∀ α κ ξ, α ∈ A → κ ∈ K → κ ∈ t α → ξ ∈ F α → κ ∈ ξ := fun α κ ξ hα hκ h4 hξ =>
    h2 α hα ξ hξ κ (hlK _ κ hκ h4)
  refine ⟨_, isClubSeq_lam hO hA hF h1
    (fun α hα ξ hξ z hz => h2 α hα ξ hξ z ((hl _ z).2 (.inl hz)))
    (fun α β hα hβ hαβ ξ hξ hξ' => ?_) (fun μ hμ hμδ hs => ?_) fun μ hμ hμδ α hα h => ?_⟩
  · have hξt : ξ ∈ t α := hξ.elim (fun h => (hKO _ (ht α hα).1).trans ((h1 α hα).1 ξ h) (hαt α hα))
      fun h => h ▸ hαt α hα
    rcases (hKO _ (ht α hα).1).trichotomy (hKO _ (ht β hβ).1) with h | h | h
    · exact mem_asymm hξt (h3 β _ ξ hβ (ht α hα).1 h hξ')
    · have h4 := ht α hα
      have h5 : ξ ∈ app (app D (t α)) α ∨ ξ = α := hξ
      rw [h] at h4 h5
      exact (hD _ h4.1).notMem h4.2 (ht β hβ).2 (fun h => mem_irrefl β (h ▸ hαβ)) h5 hξ'
    · exact mem_asymm hαβ (((hB _ _).1 (ht α hα).2).2.2 _ (ht β hβ).1 h |>
        (hO.mem (hA α hα)).trans (hαt β hβ))
  · have hμO := hμ.1.1
    rcases hK.inter_or_bound hO hμO hμδ hμ.1.2.1 with ⟨-, h4⟩ | ⟨β₀, hβ₀, h4⟩
    · -- `K` is disjoint from the union
      obtain ⟨ξ, hξ, hξK⟩ := hs.exists_mem_club hμO h4
      obtain ⟨α, hα, h5⟩ := (mem_bigU hF).1 (mem_inter.1 hξ).1
      have h6 := (hKO _ (ht α hα).1).trans ((h1 α hα).1 ξ h5) (hαt α hα)
      exact (mem_irrefl ξ (h3 α ξ ξ hα (mem_inter.1 hξK).1 h6 h5)).elim
    · -- the least `c ∈ K` with `μ ≤ c`
      obtain ⟨c₀, hc₀, h5⟩ := hK.2.1 β₀ (hμδ β₀ hβ₀)
      have h6 : μ ⊆ c₀ := ((hKO c₀ hc₀).not_mem_iff hμO).1 fun h =>
        mem_irrefl β₀ (h4 c₀ hc₀ h β₀ h5)
      obtain ⟨c, hcO, ⟨hcK, hμc⟩, hmin⟩ := (hKO c₀ hc₀).exists_least
        (P := fun c => c ∈ K ∧ μ ⊆ c) ⟨hc₀, h6⟩
      have hs1 := hs.tail (StatO.smallCard hμ hs) hβ₀
      -- above `β₀` the union is the union for `B c`
      have h7 : ∀ ξ, ξ ∈ sep (bigU A F ∩ μ) (fun ξ => β₀ ∈ ξ) →
          ∃ α, α ∈ A ∧ t α = c ∧ ξ ∈ F α ∧ ξ ∈ μ := fun ξ hξ => by
        obtain ⟨h8, h9⟩ := (mem_sep).1 hξ
        obtain ⟨h8, hξμ⟩ := mem_inter.1 h8
        obtain ⟨α, hα, h10⟩ := (mem_bigU hF).1 h8
        refine ⟨α, hα, ?_, h10, hξμ⟩
        obtain ⟨htK, -⟩ := ht α hα
        rcases (hKO _ htK).trichotomy hcO with h11 | h11 | h11
        · have h12 : t α ∈ μ := by
            by_contra hcon
            exact hmin _ h11 ⟨htK, ((hKO _ htK).not_mem_iff hμO).1 hcon⟩
          have h13 := (hKO _ htK).trans ((h1 α hα).1 ξ h10) (hαt α hα)
          exact (mem_asymm h9 (h4 _ htK h12 ξ h13)).elim
        · exact h11
        · exact (mem_asymm (h3 α c ξ hα hcK h11 h10) (hμc ξ hξμ)).elim
      obtain ⟨α, hα, h8⟩ := (((hD c hcK).2.2.2 μ hμ hμc).1.resolve_left fun h =>
        h (hs1.mono fun ξ hξ => by
          obtain ⟨α, hα, rfl, h8, h9⟩ := h7 ξ hξ
          exact mem_inter.2 ⟨(mem_bigU).2 ⟨α, (ht α hα).2, h8⟩, h9⟩))
      have hαA := ((hB c α).1 hα).1
      have h9 : t α = c := by
        obtain ⟨-, h10, h11⟩ := (hB c α).1 hα
        obtain ⟨-, h12⟩ := ht α hαA
        rcases (hKO _ (ht α hαA).1).trichotomy hcO with h13 | h13 | h13
        · exact (mem_asymm (hαt α hαA) (h11 _ (ht α hαA).1 h13)).elim
        · exact h13
        · exact (mem_asymm h10 (((hB _ _).1 h12).2.2 c hcK h13)).elim
      exact ⟨α, hαA, by rw [← h9] at h8; exact h8⟩
  · obtain ⟨htK, hαB⟩ := ht α hα
    have hμt := (hKO _ htK).trans ((h1 α hα).1 μ h) (hαt α hα)
    exact ((hD _ htK).2.2.2 μ hμ ((hKO _ htK).1 μ hμt)).2 α hαB h

/-- For every ordinal `δ`, a set of regular cardinals below `δ` that is nowhere stationary up to `δ`
has a sequence of disjoint clubs. -/
theorem exists_isClubSeq (hδ : IsOrd δ) : ∀ γ A, IsOrd γ → A ⊆ δ → (∀ α, α ∈ A → IsReg α) →
    NowhereStat δ A → (∀ α, α ∈ A → γ ∈ α) → ∃ C, IsClubSeq δ γ A C := by
  refine IsOrd.induction (P := fun δ => ∀ γ A, IsOrd γ → A ⊆ δ → (∀ α, α ∈ A → IsReg α) →
    NowhereStat δ A → (∀ α, α ∈ A → γ ∈ α) → ∃ C, IsClubSeq δ γ A C) (fun δ hδ ih => ?_) hδ
    (by prove_def)
  intro γ A hγ hA hreg hns hγA
  rcases hδ.cases with rfl | ⟨θ, hθ, rfl⟩ | hL
  · have h : ∀ α, α ∉ A := fun α hα => notMem_empty α (hA α hα)
    exact ⟨_, isClubSeq_lam (F := fun α => α) isOrd_empty hA (.var 0) (fun α hα => (h α hα).elim)
      (fun α hα => (h α hα).elim) (fun α _ hα => (h α hα).elim)
      (fun μ hμ hμδ => (notMem_empty _ (hμδ _ hμ.1.2.1.choose_spec)).elim)
      fun _ _ _ α hα => (h α hα).elim⟩
  · have hθδ : θ ∈ succ θ := mem_succ.2 (.inr rfl)
    have hθs : θ ⊆ succ θ := fun z hz => mem_succ.2 (.inl hz)
    have h1 : ∀ B, B ⊆ A → B ⊆ θ → ∃ D, IsClubSeq θ γ B D := fun B hBA hBθ =>
      ih θ hθδ γ B hγ hBθ (fun α hα => hreg α (hBA α hα)) (fun μ hμ hμθ h =>
        hns μ hμ (Subset.trans hμθ hθs) (h.mono fun ξ hξ =>
          mem_inter.2 ⟨hBA ξ (mem_inter.1 hξ).1, (mem_inter.1 hξ).2⟩))
        fun α hα => hγA α (hBA α hα)
    by_cases hθA : θ ∈ A
    · obtain ⟨D, hD⟩ := h1 (A ∩ θ) (fun ξ hξ => (mem_inter.1 hξ).1) fun ξ hξ => (mem_inter.1 hξ).2
      exact IsClubSeq.succ_step (hreg θ hθA) hθA hA hreg (hns θ (hreg θ hθA) hθs) hγA hD
    · obtain ⟨D, h2, h3, h4, h5⟩ := h1 A (Subset.refl A) fun α hα =>
        (mem_succ.1 (hA α hα)).resolve_right fun h => hθA (h ▸ hα)
      refine ⟨D, h2.isFn.isFunc fun α hα => mem_power.2 (Subset.trans
        (mem_power.1 (h2.app_mem hα)) hθs), h3, h4, fun μ hμ hμδ => h5 μ hμ ?_⟩
      rcases (hμ.1.1.subset_iff hθ.succ).1 hμδ with h | h
      · exact (hμ.1.1.mem_succ_iff hθ).1 h
      · have h6 := hμ.1.2.2 θ (h ▸ hθδ)
        exact (mem_irrefl μ (by rwa [← h] at h6)).elim
  · exact IsClubSeq.limit_step hL hγ hA hreg hns hγA ih

end Sequences

/-- **Lemma** (`Lemma: C-Sequence for NWS`). Let `A` be a nowhere stationary set of regular
cardinals below the regular cardinal `δ`, all of them above `γ`. There are clubs `C_α` in `α`, for
`α ∈ A`, with no points below `γ`, for which the sets `C_α ∪ {α}` are pairwise disjoint. For a
regular cardinal `μ ≤ δ`, either the union of the sets `C_α ∩ μ` is not stationary in `μ`, or one
of them is a club in `μ`; and if `μ ∈ C_α`, then `C_α ∩ μ` is a club in `μ`. -/
theorem NowhereStat.exists_clubs {δ γ A : V} (hδ : IsReg δ) (hγ : γ ∈ δ) (hA : A ⊆ δ)
    (hreg : ∀ α, α ∈ A → IsReg α) (hns : NowhereStat δ A) (hγA : ∀ α, α ∈ A → γ ∈ α) :
    ∃ C, IsFunc C A (power δ) ∧
      (∀ α, α ∈ A → IsClub α (app C α) ∧ ∀ ξ, ξ ∈ app C α → γ ⊆ ξ) ∧
      (∀ α β, α ∈ A → β ∈ A → α ≠ β →
        ∀ ξ, ξ ∈ app C α ∪ upair α α → ξ ∉ app C β ∪ upair β β) ∧
      ∀ μ, IsReg μ → μ ⊆ δ →
        (¬ StatO μ (bigU A (app C) ∩ μ) ∨ ∃ α, α ∈ A ∧ IsClub μ (app C α ∩ μ)) ∧
        ∀ α, α ∈ A → μ ∈ app C α → IsClub μ (app C α ∩ μ) :=
  exists_isClubSeq hδ.1.1 γ A (hδ.1.1.mem hγ) hA hreg hns hγA

end SetModel
