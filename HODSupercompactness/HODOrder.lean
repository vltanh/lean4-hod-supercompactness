module

public import SetModel.OrdinalDefinability.HOD
public import SetModel.SetTheory.BethFixed
public import SetModel.SetTheory.FinSeqOrder
public import SetModel.UniversallyBaire.Trees
public import PrikryForcing.Ultrapower.Covers

/-!
# The canonical well-order of HOD

The well-order of Section 2.1 of the paper. A tuple `⟨θ, n, s⟩` defines `x` (`IsDefBy θ n s x`) when
`θ` is a fixed point of the beth function, `n` codes a formula and the number of its parameters, `s`
is a finite sequence of ordinals below `θ`, and `x` is the only element of `V_θ` that satisfies the
formula in `V_θ` with the parameters `s`. The code of `x` is the least tuple that defines it, and
`wo x y` says that the code of `x` precedes that of `y`.

* `exists_isDefBy`: every ordinal definable set is defined by a tuple.
* `wo_trichotomy`, `not_wo_self`, `wo.trans`, `exists_wo_least`: the order is linear on the sets
  with a code, and a definable class with an element that has a code has a least one.
* `wo_iff`: the order is absolute, on `V_l`, for an end embedding that covers `V_l`, if every
  element of `V_l` is defined by a tuple with `θ < l`. There are arbitrarily large fixed points `l`
  of the beth function with this property (`exists_isBeth_isDefBy`).

## Representation

Satisfaction in `V_θ` is given on finite sequences, which carry their length. So the number `n`
codes the pair of the number of parameters and the number of the formula.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section Defs

variable [IsZF V]

/-- The set `x` is defined in `V_θ` from the ordinals `s` by the formula with the code `n`. -/
def IsDefBy (θ n s x : V) : Prop :=
  IsBeth θ ∧ ∃ m k, m ∈ (omega : V) ∧ k ∈ (omega : V) ∧ n = pr m k ∧ IsFunc s m θ ∧ x ∈ Vs θ ∧
    ∀ y, y ∈ Vs θ → (y = x ↔ snoc s y ∈ Sat (Vs θ) (hfe k))

@[defn] protected theorem DP.isDefBy {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) : DP fun c => IsDefBy (f c) (g c) (h c) (k c) := by
  unfold IsDefBy; prove_def

/-- The lexicographic order of tuples. -/
def TupLt (θ n s θ' n' s' : V) : Prop := θ ∈ θ' ∨ θ = θ' ∧ (n ∈ n' ∨ n = n' ∧ SeqLt s s')

@[defn] protected theorem DP.tupLt {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => TupLt (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold TupLt; prove_def

/-- `⟨θ, n, s⟩` is the code of `x`: the least tuple that defines it. -/
def IsHODCode (x θ n s : V) : Prop :=
  IsDefBy θ n s x ∧ ∀ θ' n' s', IsDefBy θ' n' s' x → ¬ TupLt θ' n' s' θ n s

@[defn] protected theorem DP.isHODCode {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) : DP fun c => IsHODCode (f c) (g c) (h c) (k c) := by
  unfold IsHODCode; prove_def

/-- The canonical well-order of HOD: the code of `x` precedes the code of `y`. -/
def wo (x y : V) : Prop :=
  ∃ θ n s θ' n' s', IsHODCode x θ n s ∧ IsHODCode y θ' n' s' ∧ TupLt θ n s θ' n' s'

@[defn] protected theorem DP.wo {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => wo (f c) (g c) := by unfold SetModel.wo; prove_def

end Defs

/-! ### One formula defines the order in all models -/

section Uniform

variable {f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.isDefBy (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UP fun A c => IsDefBy (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  unfold IsDefBy IsBeth; prove_up

@[defnu] protected theorem UP.tupLt (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄)
    (h₅ : UT f₅) (h₆ : UT f₆) :
    UP fun A c => TupLt (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  unfold TupLt SeqLt; prove_up

@[defnu] protected theorem UP.wo (h₁ : UT f₁) (h₂ : UT f₂) :
    UP fun A c => wo (f₁ A c) (f₂ A c) := by
  unfold SetModel.wo IsHODCode; prove_up

end Uniform

/-! ### Least tuples -/

section Order

variable [IsZF V]

/-- `⟨θ, n, s⟩` has the form of a tuple: `s` is a sequence of ordinals below `θ` of the length coded
by `n`. -/
def IsTup (θ n s : V) : Prop :=
  IsOrd θ ∧ ∃ m k, m ∈ (omega : V) ∧ k ∈ (omega : V) ∧ n = pr m k ∧ IsFunc s m θ

@[defn] protected theorem DP.isTup {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => IsTup (f c) (g c) (h c) := by unfold IsTup; prove_def

theorem IsDefBy.isTup {θ n s x : V} (h : IsDefBy θ n s x) : IsTup θ n s :=
  let ⟨h1, m, k, hm, hk, h2, h3, _⟩ := h; ⟨h1.1.1, m, k, hm, hk, h2, h3⟩

theorem IsTup.isOrd_snd {θ n s : V} (h : IsTup θ n s) : IsOrd n := by
  obtain ⟨-, m, k, hm, hk, rfl, -⟩ := h
  exact isOrd_omega.mem (pr_mem hm hk)

theorem IsDefBy.unique {θ n s x y : V} (h : IsDefBy θ n s x) (h' : IsDefBy θ n s y) : x = y := by
  obtain ⟨-, m, k, hm, hk, rfl, -, hx, h1⟩ := h
  obtain ⟨-, m', k', hm', hk', h2, -, hy, h3⟩ := h'
  obtain ⟨-, rfl⟩ := pr_inj hm hk hm' hk' h2
  exact (h3 x hx).2 ((h1 x hx).1 rfl)

theorem tupLt_trichotomy {θ n s θ' n' s' : V} (h : IsTup θ n s) (h' : IsTup θ' n' s') :
    TupLt θ n s θ' n' s' ∨ (θ = θ' ∧ n = n' ∧ s = s') ∨ TupLt θ' n' s' θ n s := by
  rcases h.1.trichotomy h'.1 with h1 | rfl | h1
  · exact .inl (.inl h1)
  · rcases h.isOrd_snd.trichotomy h'.isOrd_snd with h2 | rfl | h2
    · exact .inl (.inr ⟨rfl, .inl h2⟩)
    · obtain ⟨hθ, m, k, hm, hk, h3, hs⟩ := h
      obtain ⟨-, m', k', hm', hk', h4, hs'⟩ := h'
      obtain ⟨rfl, -⟩ := pr_inj hm hk hm' hk' (h3.symm.trans h4)
      rcases seqLt_trichotomy hθ (mem_FinSeq.2 ⟨m, hm, hs⟩) (mem_FinSeq.2 ⟨m, hm, hs'⟩) with
        h5 | h5 | h5
      · exact .inl (.inr ⟨rfl, .inr ⟨rfl, h5⟩⟩)
      · exact .inr (.inl ⟨rfl, rfl, h5⟩)
      · exact .inr (.inr (.inr ⟨rfl, .inr ⟨rfl, h5⟩⟩))
    · exact .inr (.inr (.inr ⟨rfl, .inl h2⟩))
  · exact .inr (.inr (.inl h1))

/-- A nonempty set of finite sequences of ordinals has an element with no smaller one. -/
theorem exists_seqLt_least {θ S : V} (hθ : IsOrd θ) (hS : S ⊆ FinSeq θ) (hne : ∃ s, s ∈ S) :
    ∃ s, s ∈ S ∧ ∀ t, t ∈ S → ¬ SeqLt t s := by
  obtain ⟨s, hs, h⟩ := exists_seqLeast hθ hS hne
  refine ⟨s, hs, fun t ht h1 => ?_⟩
  rcases h t ht with rfl | h2
  · exact seqLt_irrefl _ h1
  · exact seqLt_irrefl _ (h1.trans hθ (hS t ht) (hS s hs) (hS t ht) h2)

/-- A definable nonempty class of tuples has a least element. -/
theorem exists_tupLt_least {Q : V → V → V → Prop}
    (hQ : DP fun c : Fin 3 → V => Q (c 0) (c 1) (c 2)) (ht : ∀ θ n s, Q θ n s → IsTup θ n s)
    (hne : ∃ θ n s, Q θ n s) :
    ∃ θ n s, Q θ n s ∧ ∀ θ' n' s', Q θ' n' s' → ¬ TupLt θ' n' s' θ n s := by
  have hQ' : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h →
      DP fun c => Q (f c) (g c) (h c) := fun hf hg hh => DP.comp₃ hQ hf hg hh
  obtain ⟨θ, n, s, h⟩ := hne
  obtain ⟨θ, hθ, ⟨n, s, h⟩, h1⟩ : ∃ θ, IsOrd θ ∧ (∃ n s, Q θ n s) ∧
      ∀ γ, γ ∈ θ → ¬ ∃ n s, Q γ n s :=
    ⟨_, lst_spec (P := fun θ => ∃ n s, Q θ n s) (ht _ _ _ h).1 ⟨n, s, h⟩⟩
  obtain ⟨n, -, ⟨s, h⟩, h2⟩ : ∃ n, IsOrd n ∧ (∃ s, Q θ n s) ∧ ∀ γ, γ ∈ n → ¬ ∃ s, Q θ γ s :=
    ⟨_, lst_spec (P := fun n => ∃ s, Q θ n s) (ht _ _ _ h).isOrd_snd ⟨s, h⟩⟩
  obtain ⟨-, m, k, hm, hk, hn, hs⟩ := ht _ _ _ h
  have hlen : ∀ t, Q θ n t → IsFunc t m θ := fun t h3 => by
    obtain ⟨-, m', k', hm', hk', hn', ht'⟩ := ht _ _ _ h3
    obtain ⟨rfl, -⟩ := pr_inj hm hk hm' hk' (hn.symm.trans hn')
    exact ht'
  obtain ⟨t, ht', hmin⟩ := exists_seqLt_least (S := sep (funcs m θ) fun t => Q θ n t) hθ
    (fun t h3 => mem_FinSeq.2 ⟨m, hm, mem_funcs.1 ((mem_sep).1 h3).1⟩)
    ⟨s, (mem_sep).2 ⟨mem_funcs.2 hs, h⟩⟩
  refine ⟨θ, n, t, ((mem_sep).1 ht').2, fun θ' n' s' h3 => ?_⟩
  rintro (h4 | ⟨rfl, h4 | ⟨rfl, h4⟩⟩)
  · exact h1 θ' h4 ⟨n', s', h3⟩
  · exact h2 n' h4 ⟨s', h3⟩
  · exact hmin s' ((mem_sep).2 ⟨mem_funcs.2 (hlen s' h3), h3⟩) h4

/-! ### The order -/

theorem IsHODCode.unique {x θ n s θ' n' s' : V} (h : IsHODCode x θ n s)
    (h' : IsHODCode x θ' n' s') :
    θ = θ' ∧ n = n' ∧ s = s' := by
  rcases tupLt_trichotomy h.1.isTup h'.1.isTup with h1 | h1 | h1
  · exact (h'.2 _ _ _ h.1 h1).elim
  · exact h1
  · exact (h.2 _ _ _ h'.1 h1).elim

theorem exists_isHODCode {x : V} (h : ∃ θ n s, IsDefBy θ n s x) : ∃ θ n s, IsHODCode x θ n s :=
  exists_tupLt_least (Q := fun θ n s => IsDefBy θ n s x) (by prove_def)
    (fun _ _ _ h => h.isTup) h

/-- Two sets with codes are comparable. -/
theorem wo_trichotomy {x y : V} (hx : ∃ θ n s, IsDefBy θ n s x) (hy : ∃ θ n s, IsDefBy θ n s y) :
    wo x y ∨ x = y ∨ wo y x := by
  obtain ⟨θ, n, s, h⟩ := exists_isHODCode hx
  obtain ⟨θ', n', s', h'⟩ := exists_isHODCode hy
  rcases tupLt_trichotomy h.1.isTup h'.1.isTup with h1 | ⟨rfl, rfl, rfl⟩ | h1
  · exact .inl ⟨_, _, _, _, _, _, h, h', h1⟩
  · exact .inr (.inl (h.1.unique h'.1))
  · exact .inr (.inr ⟨_, _, _, _, _, _, h', h, h1⟩)

/-- A definable class with an element that has a code has a `wo`-least element. -/
theorem exists_wo_least {𝒜 : V → Prop} (h𝒜 : DP fun c : Fin 1 → V => 𝒜 (c 0))
    (hne : ∃ x, 𝒜 x ∧ ∃ θ n s, IsDefBy θ n s x) :
    ∃ x, 𝒜 x ∧ (∃ θ n s, IsDefBy θ n s x) ∧ ∀ y, 𝒜 y → ¬ wo y x := by
  have h𝒜' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => 𝒜 (f c) := fun hf =>
    DP.comp₁ h𝒜 hf
  obtain ⟨x, hx, θ, n, s, h⟩ := hne
  obtain ⟨θ, n, s, ⟨x, hx, h⟩, hmin⟩ := exists_tupLt_least
    (Q := fun θ n s => ∃ x, 𝒜 x ∧ IsDefBy θ n s x) (by prove_def)
    (fun _ _ _ ⟨_, _, h⟩ => h.isTup) ⟨θ, n, s, x, hx, h⟩
  have hc : IsHODCode x θ n s := ⟨h, fun θ' n' s' h1 => hmin _ _ _ ⟨x, hx, h1⟩⟩
  refine ⟨x, hx, ⟨θ, n, s, h⟩, fun y hy ⟨θ₁, n₁, s₁, θ₂, n₂, s₂, h1, h2, h3⟩ => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := h2.unique hc
  exact hmin _ _ _ ⟨y, hy, h1.1⟩ h3

theorem wo.exists_left {x y : V} (h : wo x y) : ∃ θ n s, IsDefBy θ n s x :=
  let ⟨θ, n, s, _, _, _, h, _⟩ := h; ⟨θ, n, s, h.1⟩

theorem wo.exists_right {x y : V} (h : wo x y) : ∃ θ n s, IsDefBy θ n s y :=
  let ⟨_, _, _, θ, n, s, _, h, _⟩ := h; ⟨θ, n, s, h.1⟩

theorem not_wo_self (x : V) : ¬ wo x x := fun h => by
  obtain ⟨y, rfl, -, h1⟩ := exists_wo_least (𝒜 := fun y => y = x) (by prove_def)
    ⟨x, rfl, h.exists_left⟩
  exact h1 _ rfl h

theorem wo.trans {x y z : V} (h : wo x y) (h' : wo y z) : wo x z := by
  by_contra hcon
  -- otherwise the set of the three elements has no least element
  obtain ⟨w, hw, -, h1⟩ := exists_wo_least (𝒜 := fun w => w = x ∨ w = y ∨ w = z) (by prove_def)
    ⟨x, .inl rfl, h.exists_left⟩
  rcases hw with rfl | rfl | rfl
  · rcases wo_trichotomy h.exists_left h'.exists_right with h2 | rfl | h2
    · exact hcon h2
    · exact h1 _ (.inr (.inl rfl)) h'
    · exact h1 _ (.inr (.inr rfl)) h2
  · exact h1 _ (.inl rfl) h
  · exact h1 _ (.inr (.inl rfl)) h'

/-- Every ordinal definable set is defined by a tuple. -/
theorem exists_isDefBy {x : V} (hx : IsOD ∅ x) : ∃ θ n s, IsDefBy θ n s x := by
  obtain ⟨α, β, n, hα, hβ, hn, h⟩ := hx
  obtain ⟨φ, hφ⟩ : UP.{u} fun A (c : Fin 4 → A) => IsDefAt (c 0) (c 1) (c 2) ∅ (c 3) := by prove_up
  obtain ⟨G, hG, hGo, hG'⟩ := exists_reflecting_op (V := V) φ
  obtain ⟨α₀, hα₀, hc⟩ := exists_Vs_bound ![α, β, n, x]
  obtain ⟨θ, hθ, h1, h2⟩ := exists_isBeth hα₀ hG hGo
  have h3 := Vs_mono hα₀ hθ.1.1 (hθ.1.1.1 _ h1)
  obtain ⟨k, hk, h4⟩ := exists_hfe (code_mem_Vs (V := V) φ)
  have hmem : ∀ {γ : V}, IsOrd γ → γ ∈ Vs θ → γ ∈ θ := fun hγ h5 => by
    rwa [mem_Vs hθ.1.1, rk_ord hγ] at h5
  refine ⟨θ, pr (num 3) k, sq ![α, β, n], hθ, num 3, k, num_mem_omega 3, hk, rfl,
    isFunc_sq fun i => ?_, h3 _ (hc 3), fun y hy => ?_⟩
  · fin_cases i
    · exact hmem hα (h3 _ (hc 0))
    · exact hmem hβ (h3 _ (hc 1))
    · exact hmem (isOrd_omega.mem hn) (h3 _ (hc 2))
  · have h5 : ∀ i, (![α, β, n, y] : Fin 4 → V) i ∈ Vs θ := fun i => by
      fin_cases i <;> [exact h3 _ (hc 0); exact h3 _ (hc 1); exact h3 _ (hc 2); exact hy]
    rw [h4, show snoc (sq ![α, β, n]) y = sq ![α, β, n, y] from rfl, sq_mem_Sat φ h5,
      hG' θ hθ.1 h2 _ h5, ← hφ ⟨V⟩ ![α, β, n, y] ]
    exact ⟨fun h6 => h6 ▸ h, fun h6 => IsDefAt.unique h6 h⟩

/-- If every set is ordinal definable, then there are arbitrarily large fixed points `l` of the beth
function such that every element of `V_l` is defined by a tuple with `θ < l`. -/
theorem exists_isBeth_isDefBy (hV : ∀ x : V, IsOD ∅ x) {α₀ : V} (hα₀ : IsOrd α₀) :
    ∃ l : V, IsBeth l ∧ α₀ ∈ l ∧ ∀ x, x ∈ Vs l → ∃ θ n s, θ ∈ l ∧ IsDefBy θ n s x := by
  let t : V → V := fun x => lst fun θ => ∃ n s, IsDefBy θ n s x
  have ht : ∀ x, IsOrd (t x) ∧ ∃ n s, IsDefBy (t x) n s x := fun x => by
    obtain ⟨θ, n, s, h⟩ := exists_isDefBy (hV x)
    obtain ⟨h1, h2, -⟩ := lst_spec (P := fun θ => ∃ n s, IsDefBy θ n s x) h.isTup.1 ⟨n, s, h⟩
    exact ⟨h1, h2⟩
  obtain ⟨l, hl, h1, h2⟩ := exists_isBeth hα₀ (G := fun α => bigU (Vs (succ α)) fun x => succ (t x))
    (by prove_def) fun α _ => isOrd_sUnion fun z hz => by
      obtain ⟨x, -, rfl⟩ := (mem_repl).1 hz; exact (ht x).1.succ
  refine ⟨l, hl, h1, fun x hx => ?_⟩
  obtain ⟨n, s, h3⟩ := (ht x).2
  refine ⟨t x, n, s, hl.1.1.1 _ (h2 (rk x) ((mem_Vs hl.1.1).1 hx)) _ ?_, h3⟩
  exact (mem_bigU).2 ⟨x, mem_Vs_succ_rk x, mem_succ.2 (.inr rfl)⟩

end Order

/-! ### Absoluteness -/

section Absolute

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) {l : U}

@[simp] theorem EndEmb.map_hfe (x : W) : e (hfe x) = hfe (e x) := by
  refine e.map_recV (fun n g _ => ?_) x
  rw [← e.map_ran, ← e.map_sUnion, ← e.map_union]
  refine e.map_sep fun w _ => ?_
  constructor
  · rintro ⟨m, k, hm, hk, h1, h2⟩
    rw [← e.map_omega] at hm hk
    obtain ⟨m, hm', rfl⟩ := e.mem_map.1 hm
    obtain ⟨k, hk', rfl⟩ := e.mem_map.1 hk
    rw [← e.map_app, ← e.map_app, e.eq_iff, e.mem_iff] at h2
    exact ⟨m, k, hm', hk', e.eq_iff.1 (h1.trans (e.map_pr m k).symm), h2⟩
  · rintro ⟨m, k, hm, hk, rfl, h2⟩
    rw [← e.eq_iff, ← e.mem_iff, e.map_app, e.map_app] at h2
    exact ⟨e m, e k, e.mem_omega_iff.2 hm, e.mem_omega_iff.2 hk, e.map_pr m k, h2⟩

theorem seqLt_iff {s t : W} : SeqLt (e s) (e t) ↔ SeqLt s t := by
  unfold SeqLt
  rw [← e.map_dom, ← e.map_dom, e.mem_iff, e.eq_iff, e.exists_mem]
  refine or_congr_right (and_congr_right fun _ => exists_congr fun k => and_congr_right fun _ => ?_)
  rw [← e.map_rst, ← e.map_rst, e.eq_iff, ← e.map_app, ← e.map_app, e.mem_iff]

theorem tupLt_iff {θ n s θ' n' s' : W} :
    TupLt (e θ) (e n) (e s) (e θ') (e n') (e s') ↔ TupLt θ n s θ' n' s' := by
  unfold TupLt; simp [seqLt_iff]

variable {e} (he : e.Covers l) (hl : IsLim l)

include he hl

theorem isDefBy_iff {θ n s x : W} (hθ : e θ ∈ l) :
    IsDefBy (e θ) (e n) (e s) (e x) ↔ IsDefBy θ n s x := by
  unfold IsDefBy
  rw [he.isBeth_iff hl hθ, ← he.map_Vs hl hθ]
  refine and_congr_right fun _ => ?_
  have key : ∀ {k : W},
      (∀ y, y ∈ e (Vs θ) → (y = e x ↔ snoc (e s) y ∈ Sat (e (Vs θ)) (hfe (e k)))) ↔
      ∀ y, y ∈ Vs θ → (y = x ↔ snoc s y ∈ Sat (Vs θ) (hfe k)) := fun {k} => by
    rw [e.forall_mem]
    simp only [← e.map_snoc, ← e.map_hfe, ← e.map_Sat, e.mem_iff, e.eq_iff]
  constructor
  · rintro ⟨m, k, hm, hk, h1, h2, h3, h4⟩
    rw [← e.map_omega] at hm hk
    obtain ⟨m, hm', rfl⟩ := e.mem_map.1 hm
    obtain ⟨k, hk', rfl⟩ := e.mem_map.1 hk
    exact ⟨m, k, hm', hk', e.eq_iff.1 (h1.trans (e.map_pr m k).symm), e.isFunc_iff.1 h2,
      e.mem_iff.1 h3, key.1 h4⟩
  · rintro ⟨m, k, hm, hk, rfl, h2, h3, h4⟩
    exact ⟨e m, e k, e.mem_omega_iff.2 hm, e.mem_omega_iff.2 hk, e.map_pr m k,
      e.isFunc_iff.2 h2, e.mem_iff.2 h3, key.2 h4⟩

/-- A tuple with `θ < l` that defines an element of the range is in the range. -/
theorem exists_isDefBy_lift {θ n s : U} {x : W} (hθ : θ ∈ l) (h : IsDefBy θ n s (e x)) :
    ∃ θ' n' s', θ = e θ' ∧ n = e n' ∧ s = e s' ∧ IsDefBy θ' n' s' x := by
  have h' := h
  obtain ⟨-, m, k, hm, hk, rfl, hs, -⟩ := h
  rw [← e.map_omega] at hm hk
  obtain ⟨m, hm', rfl⟩ := e.mem_map.1 hm
  obtain ⟨k, hk', rfl⟩ := e.mem_map.1 hk
  obtain ⟨θ, rfl⟩ := he θ (ord_mem_Vs hl hθ)
  have h2 : e m ∈ l := by
    rw [e.map_omega] at hm
    exact hl.1.trans hm (hl.1.trans h'.1.2.1 hθ)
  obtain ⟨s, -, rfl⟩ := he.exists_func hl (ord_mem_Vs hl h2) (ord_mem_Vs hl hθ) hs
  rw [← e.map_pr] at h'
  exact ⟨θ, pr m k, s, rfl, (e.map_pr m k).symm, rfl, (isDefBy_iff he hl hθ).1 h'⟩

omit [IsZF W] he in
theorem TupLt.fst_mem {θ n s θ' n' s' : U} (h : TupLt θ n s θ' n' s') (hθ : θ' ∈ l) : θ ∈ l := by
  rcases h with h | ⟨rfl, -⟩
  · exact hl.1.trans h hθ
  · exact hθ

theorem isHODCode_iff {θ n s x : W} (hθ : e θ ∈ l) :
    IsHODCode (e x) (e θ) (e n) (e s) ↔ IsHODCode x θ n s := by
  unfold IsHODCode
  rw [isDefBy_iff he hl hθ]
  refine and_congr_right fun _ => ⟨fun h θ' n' s' h1 h2 => ?_, fun h θ' n' s' h1 h2 => ?_⟩
  · have h3 := (tupLt_iff e).2 h2
    exact h _ _ _ ((isDefBy_iff he hl (h3.fst_mem hl hθ)).2 h1) h3
  · obtain ⟨θ', n', s', rfl, rfl, rfl, h3⟩ := exists_isDefBy_lift he hl (h2.fst_mem hl hθ) h1
    exact h _ _ _ h3 ((tupLt_iff e).1 h2)

/-- **The canonical well-order of HOD is absolute on `V_l`**, for an end embedding that covers
`V_l`, if every element of `V_l` is defined by a tuple with `θ < l`. -/
theorem wo_iff (hcl : ∀ x : U, x ∈ Vs l → ∃ θ n s, θ ∈ l ∧ IsDefBy θ n s x) {x y : W}
    (hx : e x ∈ Vs l) (hy : e y ∈ Vs l) : wo (e x) (e y) ↔ wo x y := by
  -- the codes of the elements of `V_l` are in the range
  have key : ∀ {x : W}, e x ∈ Vs l →
      ∃ θ n s : W, e θ ∈ l ∧ IsHODCode (e x) (e θ) (e n) (e s) ∧ IsHODCode x θ n s :=
      fun {x} hx => by
    obtain ⟨θ, n, s, hθ, h⟩ := hcl _ hx
    obtain ⟨θ', n', s', h'⟩ := exists_isHODCode ⟨θ, n, s, h⟩
    have hθ' : θ' ∈ l := by
      rcases tupLt_trichotomy h'.1.isTup h.isTup with h1 | ⟨rfl, -, -⟩ | h1
      · exact h1.fst_mem hl hθ
      · exact hθ
      · exact (h'.2 _ _ _ h h1).elim
    obtain ⟨θ', n', s', rfl, rfl, rfl, -⟩ := exists_isDefBy_lift he hl hθ' h'.1
    exact ⟨θ', n', s', hθ', h', (isHODCode_iff he hl hθ').1 h'⟩
  obtain ⟨θ, n, s, -, h1, h2⟩ := key hx
  obtain ⟨θ', n', s', -, h3, h4⟩ := key hy
  constructor
  · rintro ⟨_, _, _, _, _, _, h5, h6, h7⟩
    obtain ⟨rfl, rfl, rfl⟩ := h5.unique h1
    obtain ⟨rfl, rfl, rfl⟩ := h6.unique h3
    exact ⟨_, _, _, _, _, _, h2, h4, (tupLt_iff e).1 h7⟩
  · rintro ⟨_, _, _, _, _, _, h5, h6, h7⟩
    obtain ⟨rfl, rfl, rfl⟩ := h5.unique h2
    obtain ⟨rfl, rfl, rfl⟩ := h6.unique h4
    exact ⟨_, _, _, _, _, _, h1, h3, (tupLt_iff e).2 h7⟩

end Absolute

end SetModel
