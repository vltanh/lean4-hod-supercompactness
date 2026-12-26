module

public import HODSupercompactness.ClubSequences
public import HODSupercompactness.Homogeneity

/-!
# Homogeneous forcing and HOD, and clubs for nowhere stationary sets: proofs

The theorems of the Challenge, proved from the library.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

namespace HODSupercompactnessChallenge

open SetModel

/-- Over a countable model every condition `p` of a poset belongs to a generic filter `G`, and the
extension `V[G]` exists. -/
theorem exists_genExt {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {P R p : V}
    (hP : IsPoset P R) (hp : p ∈ P) : ∃ G : Set V, IsGen P R G ∧ p ∈ G ∧
      ∃ (W : Type u) (_ : L.Structure W) (_ : IsZFC W) (i : V → W), IsGenExt G W i :=
  exists_isGenExt hP hp

/-- Two generic extensions by the same filter are isomorphic over the ground model. -/
theorem genExt_unique {V : Type u} [L.Structure V] [IsZFC V] {P R : V} {G : Set V}
    (hP : IsPoset P R) (hG : IsGen P R G) {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W]
    [IsZFC U] {i : V → W} {k : V → U} (hi : IsGenExt G W i) (hk : IsGenExt G U k) :
    ∃ e : W ≃[L] U, ∀ x, e (i x) = k x :=
  hi.exists_equiv_of hP hG hk

/-- **Lemma** (`Lemma: Almost Homogeneity`). Let `(P, R)` be homogeneous modulo equivalence. Any two
generic extensions of `V` by `(P, R)` satisfy the same formulas about elements of `V`. -/
theorem almostHomogeneity {V : Type u} [L.Structure V] [IsZFC V] {P R : V} (hP : IsPoset P R)
    (h : IsHomog P R) {G H : Set V} (hG : IsGen P R G) (hH : IsGen P R H) {W U : Type u}
    [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U] {i : V → W} {k : V → U}
    (hi : IsGenExt G W i) (hk : IsGenExt H U k) {n : ℕ} (φ : L.BoundedFormula Empty n)
    (x : Fin n → V) :
    φ.Realize Empty.elim (fun m => i (x m)) ↔ φ.Realize Empty.elim fun m => k (x m) := by
  let ℙ : ForcingNotion V := ⟨P, R, hP⟩
  have key : ∀ {G : Set V} (hG : IsGen P R G) {W : Type u} [L.Structure W] [IsZFC W] {i : V → W},
      IsGenExt G W i → (φ.Realize Empty.elim (fun m => i (x m)) ↔
        ∀ q, q ∈ P → Forces P R φ q fun m => chk (x m)) := by
    intro G hG W _ _ i hi
    have hG1 : IsGen ℙ.P ℙ.R G := hG
    let K := hG1.generic
    obtain ⟨e, he⟩ := IsGenExt.exists_equiv (G := K) hi
    have h1 := StrongHomClass.realize_boundedFormula e φ (v := Empty.elim)
      (xs := fun m => K.val (chk (x m)))
    have h2 : (e ∘ fun m => K.val (chk (x m))) = fun m => i (x m) := funext fun m => he (x m)
    rw [h2, show e ∘ (Empty.elim : Empty → K.Ext) = Empty.elim from funext fun z => z.elim] at h1
    rw [h1, K.realize_iff]
    constructor
    · rintro ⟨p, hp, h3⟩; exact (h.forces_iff hP φ x (K.mem_P hp)).1 h3
    · intro h3; obtain ⟨p, hp⟩ := K.exists_mem; exact ⟨p, hp, h3 p (K.mem_P hp)⟩
  exact (key hG hi).trans (key hH hk).symm

/-- **Lemma** (`lemma:HODincluded`). Let `(P, R)` be an ordinal definable poset that is homogeneous
modulo equivalence. Every element of the HOD of a generic extension `V[G]` is an element of the HOD
of `V`. -/
theorem hod_included {V : Type u} [L.Structure V] [IsZFC V] {P R : V} (hP : IsPoset P R)
    (h : IsHomog P R) (hPd : IsOD ∅ P) (hRd : IsOD ∅ R) {G : Set V} (hG : IsGen P R G)
    {W : Type u} [L.Structure W] [IsZFC W] {i : V → W} (hi : IsGenExt G W i) {x : W}
    (hx : HD ∅ x) : ∃ y, HD ∅ y ∧ i y = x := by
  let ℙ : ForcingNotion V := ⟨P, R, hP⟩
  have hG1 : IsGen ℙ.P ℙ.R G := hG
  obtain ⟨e, he⟩ := IsGenExt.exists_equiv (G := hG1.generic) hi
  obtain ⟨x, rfl⟩ := e.surjective x
  have h2 := (by prove_up : UP.{u} fun _ (c : Fin 1 → _) => HD ∅ (c 0)).map_iff
    e.toElementaryEmbedding ![x]
  obtain ⟨y, hy, rfl⟩ := IsHomog.hod_subset (ℙ := ℙ) h hPd hRd hG1.generic (h2.1 hx)
  exact ⟨y, hy, (he y).symm⟩

/-- **Lemma** (`Lemma: C-Sequence for NWS`). Let `A` be a nowhere stationary set of regular
cardinals below the regular cardinal `δ`, all of them above `γ`. There are clubs `C_α` in `α`, for
`α ∈ A`, with no points below `γ`, for which the sets `C_α ∪ {α}` are pairwise disjoint. For a
regular cardinal `μ ≤ δ`, either the union of the sets `C_α ∩ μ` is not stationary in `μ`, or one
of them is a club in `μ`; and if `μ ∈ C_α`, then `C_α ∩ μ` is a club in `μ`. -/
theorem exists_clubs {V : Type u} [L.Structure V] [IsZFC V] {δ γ A : V} (hδ : IsReg δ) (hγ : γ ∈ δ)
    (hA : A ⊆ δ) (hreg : ∀ α, α ∈ A → IsReg α) (hns : NowhereStat δ A)
    (hγA : ∀ α, α ∈ A → γ ∈ α) :
    ∃ C, IsFunc C A (power δ) ∧
      (∀ α, α ∈ A → IsClub α (app C α) ∧ ∀ ξ, ξ ∈ app C α → γ ⊆ ξ) ∧
      (∀ α β, α ∈ A → β ∈ A → α ≠ β →
        ∀ ξ, ξ ∈ app C α ∪ upair α α → ξ ∉ app C β ∪ upair β β) ∧
      ∀ μ, IsReg μ → μ ⊆ δ →
        (¬ StatO μ (bigU A (app C) ∩ μ) ∨ ∃ α, α ∈ A ∧ IsClub μ (app C α ∩ μ)) ∧
        ∀ α, α ∈ A → μ ∈ app C α → IsClub μ (app C α ∩ μ) :=
  hns.exists_clubs hδ hγ hA hreg hγA

end HODSupercompactnessChallenge
