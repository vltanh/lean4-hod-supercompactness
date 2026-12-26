module

public import SetModel.SetTheory.LargeCardinals
public import SetModel.SetTheory.Club
public import SetModel.SetTheory.InnerMeasures
public import SetModel.Forcing.UniformRelation
public import SetModel.OrdinalDefinability.HOD

/-!
# HOD-supercompact cardinals and the HOD hypothesis

The notions of Section 2.1 of the paper, inside a model `V` of ZF. The class HOD is `HD ∅`.

* `IsHODSupercompact κ`: for every ordinal `l` with `κ ⊆ l` there is a normal measure on
  `P_κ(V_l)` whose ultrapower `M` satisfies `HOD^M ∩ V_l = HOD ∩ V_l`. In this ultrapower a set
  `x ∈ V_l` is represented by the function `s ↦ col s x`, where `col s` is the transitive collapse
  of `s`. So `x ∈ HOD^M` means that `col s x ∈ HOD` for almost all `s`.
* `IsOmegaStrMeas μ`: the regular cardinal `μ` is `ω`-strongly measurable in HOD. For some `η < μ`
  with `(2^η)^HOD < μ`, no partition in HOD of the points of `μ` of cofinality `ω` into `η` pieces
  has only stationary pieces.
* `HODHypothesis V`: there are arbitrarily large regular cardinals that are not `ω`-strongly
  measurable in HOD.
* `InGHOD x`: every condition of every poset forces that `x` is in HOD.
* `IsWEM κ`: HOD is a weak extender model for the supercompactness of `κ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The cardinal `κ` is HOD-supercompact. -/
def IsHODSupercompact (κ : V) : Prop :=
  IsOrd κ ∧ omega ∈ κ ∧ ∀ l, IsOrd l → κ ⊆ l → ∃ U, IsNormalMeasure U κ (Vs l) ∧
    ∀ x, x ∈ Vs l → (HD ∅ x ↔ sep (Pk κ (Vs l)) (fun s => HD ∅ (col s x)) ∈ U)

@[defn] protected theorem DP.isHODSupercompact {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsHODSupercompact (f c) := by unfold IsHODSupercompact; prove_def

/-- An ordinal is a subset of the level of the cumulative hierarchy with its index. -/
theorem IsOrd.subset_Vs {l : V} (hl : IsOrd l) : l ⊆ Vs l := fun α hα => by
  rw [mem_Vs hl, rk_ord (hl.mem hα)]; exact hα

/-- Every HOD-supercompact cardinal is supercompact. -/
theorem IsHODSupercompact.isSupercompact {κ : V} (h : IsHODSupercompact κ) : IsSupercompact κ := by
  refine ⟨h.1, h.2.1, fun l hl hκl => ?_⟩
  obtain ⟨U, hU, -⟩ := h.2.2 l hl hκl
  exact hU.proj h.2.1 hl.subset_Vs

/-- `S` is a partition of `A` into the pieces `S(α)`, `α ∈ η`. -/
def IsPartOf (S η A : V) : Prop :=
  IsFunc S η (power A) ∧ ∀ ξ, ξ ∈ A → ∃ α, α ∈ η ∧ ξ ∈ app S α ∧
    ∀ β, β ∈ η → ξ ∈ app S β → β = α

@[defn] protected theorem DP.isPartOf {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => IsPartOf (f c) (g c) (h c) := by unfold IsPartOf; prove_def

/-- The cardinal `μ` is `ω`-strongly measurable in HOD. -/
def IsOmegaStrMeas (μ : V) : Prop :=
  IsReg μ ∧ omega ∈ μ ∧ ∃ η, η ∈ μ ∧
    (∃ ρ, ρ ∈ μ ∧ ∃ f, HD ∅ f ∧ IsInj f (sep (power η) (HD ∅)) ρ) ∧
    ¬ ∃ S, HD ∅ S ∧ IsPartOf S η (cofw μ) ∧ ∀ α, α ∈ η → StatO μ (app S α)

@[defn] protected theorem DP.isOmegaStrMeas {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsOmegaStrMeas (f c) := by unfold IsOmegaStrMeas; prove_def

variable (V) in
/-- **The HOD hypothesis.** -/
def HODHypothesis : Prop :=
  ∀ α : V, IsOrd α → ∃ μ : V, α ∈ μ ∧ IsReg μ ∧ omega ∈ μ ∧ ¬ IsOmegaStrMeas μ

/-- A formula that defines HOD in every model of ZF. -/
theorem exists_hodF : ∃ φ : L.BoundedFormula Empty 1, ∀ (A : ZModel.{u}) (c : Fin 1 → A),
    HD ∅ (c 0) ↔ φ.Realize Empty.elim c :=
  (by prove_up : UP.{u} fun _ (c : Fin 1 → _) => HD ∅ (c 0))

/-- The formula "`x` is in HOD". -/
noncomputable def hodF : L.BoundedFormula Empty 1 := exists_hodF.{u}.choose

theorem realize_hodF {x : V} : hodF.{u}.Realize Empty.elim ![x] ↔ HD ∅ x :=
  (exists_hodF.{u}.choose_spec ⟨V⟩ ![x]).symm

/-- The set `x` is in the generic HOD. -/
def InGHOD (x : V) : Prop :=
  ∀ P R, IsPoset P R → ∀ p, p ∈ P → Forces P R hodF.{u} p fun _ => chk x

/-- An element of the generic HOD is in the HOD of every generic extension. -/
theorem InGHOD.hd {x : V} (h : InGHOD x) {ℙ : ForcingNotion V} (G : Generic ℙ) :
    HD ∅ (G.chkEmb x) := by
  obtain ⟨p, hp⟩ := G.exists_mem
  have h1 := (G.realize_iff hodF.{u} fun _ => chk x).2 ⟨p, hp, h _ _ ℙ.isPoset p (G.mem_P hp)⟩
  refine realize_hodF.1 ?_
  convert h1 using 1
  funext i
  fin_cases i; rfl

/-- Over a countable model, a set is in the generic HOD if and only if it is in the HOD of every
generic extension. -/
theorem inGHOD_iff [Countable V] {x : V} :
    InGHOD x ↔ ∀ (ℙ : ForcingNotion V) (G : Generic ℙ), HD ∅ (G.chkEmb x) := by
  refine ⟨fun h ℙ G => h.hd G, fun h P R hP p hp => .of_dense hP hp fun r hr => ?_⟩
  let ℙ : ForcingNotion V := ⟨P, R, hP⟩
  obtain ⟨G, hG⟩ := exists_generic ℙ hr.1
  have h1 : hodF.{u}.Realize Empty.elim fun _ : Fin 1 => G.val (chk x) := by
    have h2 := realize_hodF.2 (h ℙ G)
    convert h2 using 1
    funext i
    fin_cases i; rfl
  obtain ⟨q, hq, hqF⟩ := (G.realize_iff hodF.{u} fun _ => chk x).1 h1
  obtain ⟨s, -, hsq, hsr⟩ := G.dir hq hG
  exact ⟨s, hsr, hqF.mono hP hsq⟩

/-- HOD is a weak extender model for the supercompactness of `κ`. -/
def IsWEM (κ : V) : Prop :=
  IsOrd κ ∧ omega ∈ κ ∧ ∀ X, HD ∅ X → ∃ U, IsNormalMeasure U κ X ∧
    sep (Pk κ X) (HD ∅) ∈ U ∧ HD ∅ (sep U (HD ∅))

@[defn] protected theorem DP.isWEM {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsWEM (f c) := by unfold IsWEM; prove_def

end SetModel
