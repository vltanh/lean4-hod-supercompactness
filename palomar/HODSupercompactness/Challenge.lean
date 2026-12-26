module

public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.ModelTheory.Satisfiability

/-!
# Homogeneous forcing and HOD, and clubs for nowhere stationary sets: statements

Lemmas of H. Jakob, E. Kaplan and A. Poveda, *HOD-supercompactness and the optimality of Woodin's
HOD dichotomy*, arXiv:2611.37205v1: the homogeneity lemmas of Section 2 and the lemma of Section 4
on disjoint clubs. The main theorem of the paper is not among them.

**Setting.** `V` is an arbitrary model of ZFC: a structure for the language `L` with one binary
relation symbol `∈` that satisfies `IsZFC`, which lists the axioms of ZFC as statements about `V`.
Separation and replacement range over the predicates that first-order formulas with parameters in
`V` define (`DP`). Every notion of set theory is defined inside `V`: `x ⊆ y`, `opair x y`,
`power x`, `omega` and so on are the inclusion, the pair, the power set and the natural numbers of
`V`, not of Lean. The model need not be well-founded.

**Conventions.**

* `IsPoset P R`: `(P, R)` is a poset of `V`. `Le P R q p` says that `q` extends `p`.
* `IsSelfInv D R Γ`: `Γ` is a self-inverse automorphism modulo equivalence of `(D, R)`, an
  order-preserving map `D → D` with `p ≤ Γ(Γ(p)) ≤ p` for all `p ∈ D`.
* `IsHomog P R`: the poset is homogeneous modulo equivalence. For all conditions `p` and `q` there
  are a dense set `D`, a self-inverse automorphism `Γ` modulo equivalence of `D` and a condition
  `p' ≤ p` in `D` such that `Γ(p')` and `q` are compatible.
* `IsOD ∅ x`: `x` is ordinal definable. It is defined in some `V_θ` by a formula with ordinals below
  `θ` as parameters. `HD ∅ x`: `x` is hereditarily ordinal definable, an element of HOD.
* `IsGen P R G`: `G` is a `V`-generic filter on the poset `(P, R)`. `IsGenExt G W i`: the model `W`,
  with the embedding `i : V → W`, is the generic extension `V[G]`, the least transitive model of ZFC
  that contains `V` and `G`. `exists_genExt` and `genExt_unique` say that it exists, over a countable
  model, and is unique.
* `NowhereStat δ A`: the set `A ∩ μ` is not stationary in `μ`, for every regular cardinal `μ ≤ δ`.

**Theorems.**

* `almostHomogeneity`: the paper's lemma on homogeneity. The paper states it for the forcing
  relation: if one condition forces a formula about elements of `V`, then every condition does. Here
  it is stated for the extensions: any two of them satisfy the same formulas about elements of `V`.
* `hod_included`: if the poset is also ordinal definable, then `HOD^{V[G]} ⊆ HOD^V`.
* `exists_clubs`: for a nowhere stationary set `A` of regular cardinals there are pairwise disjoint
  clubs `C_α` in the elements `α` of `A`, whose union is stationary in a regular cardinal `μ` only
  if `C_α ∩ μ` is a club in `μ` for some `α`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

/-! ### Definitions -/

namespace SetModel

section

open FirstOrder FirstOrder.Language

/-- The only relation symbol of the language of set theory. -/
inductive Rel : ℕ → Type
  | mem : Rel 2

/-- The language of set theory. -/
def L : Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V]

/-- Membership in a structure for the language of set theory. -/
instance instMembership : Membership V V :=
  ⟨fun y x => Structure.RelMap (L := L) (M := V) Rel.mem ![x, y]⟩

/-- `P` is definable over `V`, with parameters. -/
def DP {n : ℕ} (P : (Fin n → V) → Prop) : Prop :=
  (Set.univ : Set V).Definable L {c | P c}

/-- The laws of Zermelo set theory with foundation, as statements about `V`. -/
class IsZ (V : Type u) [L.Structure V] : Prop where
  ext : ∀ x y : V, (∀ z, z ∈ x ↔ z ∈ y) → x = y
  pair : ∀ x y : V, ∃ p : V, ∀ z, z ∈ p ↔ z = x ∨ z = y
  union : ∀ x : V, ∃ u : V, ∀ z, z ∈ u ↔ ∃ y, y ∈ x ∧ z ∈ y
  power : ∀ x : V, ∃ p : V, ∀ y, y ∈ p ↔ ∀ z, z ∈ y → z ∈ x
  infinity : ∃ w : V, (∃ e, e ∈ w ∧ ∀ z, z ∉ e) ∧
    ∀ x, x ∈ w → ∃ y, y ∈ w ∧ ∀ z, z ∈ y ↔ z ∈ x ∨ z = x
  foundation : ∀ x : V, (∃ y, y ∈ x) → ∃ y, y ∈ x ∧ ∀ z, z ∈ y → z ∉ x
  sep : ∀ P : V → Prop, DP (fun c : Fin 1 → V => P (c 0)) → ∀ a : V, ∃ b : V,
    ∀ x, x ∈ b ↔ x ∈ a ∧ P x

/-- The laws of Zermelo-Fraenkel set theory, as statements about `V`. -/
class IsZF (V : Type u) [L.Structure V] : Prop extends IsZ V where
  replacement : ∀ F : V → V → Prop, DP (fun c : Fin 2 → V => F (c 0) (c 1)) → ∀ a : V,
    (∀ x, x ∈ a → ∀ y z, F x y → F x z → y = z) → ∃ b : V, ∀ y, y ∈ b ↔ ∃ x, x ∈ a ∧ F x y

/-- The laws of Zermelo-Fraenkel set theory with choice, as statements about `V`. -/
class IsZFC (V : Type u) [L.Structure V] : Prop extends IsZF V where
  choice : ∀ a : V, (∀ x, x ∈ a → ∃ y, y ∈ x) →
    (∀ x y, x ∈ a → y ∈ a → (∃ z, z ∈ x ∧ z ∈ y) → x = y) →
    ∃ c : V, ∀ x, x ∈ a → ∃ y, ∀ z, z ∈ c ∧ z ∈ x ↔ z = y

instance instHasSubset : HasSubset V := ⟨fun x y => ∀ z, z ∈ x → z ∈ y⟩

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V]
variable [IsZ V]

open Classical in
/-- The set of the elements of `a` that satisfy `P`, when `P` is definable. -/
noncomputable def sep (a : V) (P : V → Prop) : V :=
  if h : DP fun c : Fin 1 → V => P (c 0) then (IsZ.sep P h a).choose else a

noncomputable instance instEmptyCollection : EmptyCollection V :=
  ⟨(IsZ.infinity (V := V)).choose_spec.1.choose⟩

/-- The unordered pair. -/
noncomputable def upair (x y : V) : V := (IsZ.pair x y).choose

/-- The union of the elements of `x`. -/
noncomputable def sUnion (x : V) : V := (IsZ.union x).choose

/-- The power set. -/
noncomputable def power (x : V) : V := (IsZ.power x).choose

noncomputable instance instUnion : Union V := ⟨fun x y => sUnion (upair x y)⟩

noncomputable instance instInter : Inter V := ⟨fun x y => sep x (· ∈ y)⟩

/-- A set is transitive when it contains the elements of its elements. -/
def IsTrans (t : V) : Prop := ∀ y, y ∈ t → y ⊆ t

/-- The ordered pair of Kuratowski. -/
noncomputable def opair (x y : V) : V := upair (upair x x) (upair x y)

/-- The product of two sets. -/
noncomputable def prod (x y : V) : V :=
  sep (power (power (x ∪ y))) fun p => ∃ a, ∃ b, a ∈ x ∧ b ∈ y ∧ p = opair a b

/-- The domain of a relation. -/
noncomputable def dom (r : V) : V := sep (sUnion (sUnion r)) fun a => ∃ b, opair a b ∈ r

/-- The range of a relation. -/
noncomputable def ran (r : V) : V := sep (sUnion (sUnion r)) fun b => ∃ a, opair a b ∈ r

/-- The value at `x` of the function `f`: the union of all `y` with `⟨x, y⟩ ∈ f`. -/
noncomputable def app (f x : V) : V := sUnion (sep (ran f) fun y => opair x y ∈ f)

/-- `f` is a function from `x` to `y`. -/
def IsFunc (f x y : V) : Prop :=
  f ⊆ prod x y ∧ ∀ a, a ∈ x → ∃ b, opair a b ∈ f ∧ ∀ b', opair a b' ∈ f → b' = b

end

section

variable {V : Type u} [L.Structure V]
variable [IsZ V]

/-- The successor `x ∪ {x}`. -/
noncomputable def succ (x : V) : V := x ∪ upair x x

/-- A set is inductive when it contains `∅` and is closed under successors. -/
def IsInductive (w : V) : Prop := ∅ ∈ w ∧ ∀ x, x ∈ w → succ x ∈ w

/-- The set of natural numbers. -/
noncomputable def omega : V :=
  sep (IsZ.infinity (V := V)).choose fun x => ∀ w : V, IsInductive w → x ∈ w

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]

/-- `g` is a function with domain `x`. -/
def IsFn (g x : V) : Prop := IsFunc g x (ran g)

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

open Classical in
/-- The set of the values `F y` for `y ∈ x`, when `F` is definable. -/
noncomputable def repl (x : V) (F : V → V) : V :=
  if h : ∃ b : V, ∀ z, z ∈ b ↔ ∃ y, y ∈ x ∧ z = F y then h.choose else ∅

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]
variable (H : V → V → V)

/-- `f` is a set of correct steps of the recursion given by `H`. -/
def IsAttempt (f : V) : Prop :=
  ∀ x v, opair x v ∈ f → ∃ g, IsFn g x ∧ g ⊆ f ∧ v = H x g

/-- `v` is the value at `x` of the recursion given by `H`. -/
def RecRel (x v : V) : Prop := ∃ f, IsAttempt H f ∧ opair x v ∈ f

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

open Classical in
/-- The operation defined by recursion on membership from `H`. -/
noncomputable def recV (H : V → V → V) (x : V) : V :=
  if h : ∃ v, RecRel H x v then h.choose else ∅

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}

/-- `x` is an ordinal: a transitive set of transitive sets. -/
def IsOrd (x : V) : Prop := IsTrans x ∧ ∀ y, y ∈ x → IsTrans y

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]

/-- A limit ordinal: nonempty and without a largest element. -/
def IsLim (α : V) : Prop := IsOrd α ∧ (∃ β, β ∈ α) ∧ ∀ β, β ∈ α → SetModel.succ β ∈ α

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

/-- The union of the `F y` for `y ∈ x`. -/
noncomputable def bigU (x : V) (F : V → V) : V := sUnion (repl x F)

/-- The level `V_α` of the cumulative hierarchy. -/
noncomputable def Vs (α : V) : V := recV (fun α g => bigU α fun β => power (app g β)) α

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]

/-- `κ` is an infinite regular cardinal: a limit ordinal in which every function from a smaller
ordinal is bounded. -/
def IsReg (κ : V) : Prop :=
  IsLim κ ∧ ∀ α, α ∈ κ → ∀ f, IsFunc f α κ → ∃ β, β ∈ κ ∧ ∀ ξ, ξ ∈ α → app f ξ ∈ β

end

section

variable {V : Type u} [L.Structure V] [IsZ V]

/-- `q ≤ p` for the relation `R` on `P`. -/
def Le (P R q p : V) : Prop := q ∈ P ∧ p ∈ P ∧ opair q p ∈ R

/-- `(P, R)` is a forcing notion: `R` is reflexive and transitive on the nonempty set `P`. -/
def IsPoset (P R : V) : Prop :=
  (∃ p, p ∈ P) ∧ (∀ p, p ∈ P → Le P R p p) ∧ ∀ p q r, Le P R p q → Le P R q r → Le P R p r

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]

/-- The set of finite subsets of `X`. -/
noncomputable def fins (X : V) : V := sep (power X) fun s =>
  ∀ C : V, ∅ ∈ C → (∀ t, t ∈ C → ∀ x, x ∈ X → t ∪ upair x x ∈ C) → s ∈ C

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

/-- Every function `μ → μ` has a nonzero closure point in `S`. -/
def StatO (μ S : V) : Prop :=
  ∀ f, IsFunc f μ μ → ∃ α, α ∈ S ∧ α ∈ μ ∧ (∃ β, β ∈ α) ∧ ∀ β, β ∈ α → app f β ∈ α

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The proper transitive closure: the members of `x`, their members, and so on. -/
noncomputable def tc (x : V) : V := recV (fun x g => x ∪ bigU x (app g)) x

/-- The set of the pairs of an element of `tc x` and its value. -/
noncomputable def recU (H : V → V → V) (x : V) : V :=
  bigU x (recV fun x g =>
    bigU x (app g) ∪ upair (opair x (H x (bigU x (app g)))) (opair x (H x (bigU x (app g)))))

/-- The operation defined by recursion along the transitive closure from `H`. -/
noncomputable def recT (H : V → V → V) (x : V) : V := H x (recU H x)

/-- The set of the finite sequences of elements of `M`. -/
noncomputable def FinSeq (M : V) : V :=
  sep (fins (prod omega M)) fun s => ∃ n, n ∈ (omega : V) ∧ IsFunc s n M

/-- The sequence `s` followed by `x`. -/
noncomputable def snoc (s x : V) : V := s ∪ upair (opair (dom s) x) (opair (dom s) x)

/-- `s` satisfies the formula coded by `c` in `(M, ∈)`; `g` gives the assignments that satisfy the
parts of the formula. -/
def SatStep (M c g s : V) : Prop :=
  (∃ i j, c = opair ∅ (opair i j) ∧ app s i = app s j) ∨
  (∃ i j, c = opair (succ ∅) (opair i j) ∧ app s i ∈ app s j) ∨
  (∃ a b, c = opair (succ (succ ∅)) (opair a b) ∧ (s ∈ app g a → s ∈ app g b)) ∨
  ∃ a, c = opair (succ (succ (succ ∅))) a ∧ ∀ x, x ∈ M → snoc s x ∈ app g a

/-- The set of the finite sequences of elements of `M` that satisfy the formula coded by `c` in
`(M, ∈)`. -/
noncomputable def Sat (M c : V) : V := recT (fun c g => sep (FinSeq M) (SatStep M c g)) c

/-- The finite sequence with the values `c 0, …, c (n - 1)`. -/
noncomputable def sq : ∀ {n : ℕ}, (Fin n → V) → V
  | 0, _ => ∅
  | n + 1, c => snoc (sq fun i : Fin n => c i.castSucc) (c (Fin.last n))

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V]

/-- The structure whose elements are the elements of the class `N`. -/
def classSub (N : V → Prop) : L.Substructure V := ⟨{x | N x}, fun f => f.elim⟩

/-- `G` is a `V`-generic filter on the set `P` of conditions with the order `R`. -/
structure IsGen [IsZF V] (P R : V) (G : Set V) : Prop where
  subset : ∀ p, p ∈ G → p ∈ P
  up : ∀ p q, p ∈ G → Le P R p q → q ∈ G
  dir : ∀ p q, p ∈ G → q ∈ G → ∃ r, r ∈ G ∧ Le P R r p ∧ Le P R r q
  meets : ∀ D : V, (∀ p, p ∈ P → ∃ d, d ∈ D ∧ Le P R d p) → ∃ d, d ∈ D ∧ d ∈ G

/-- The model `W`, with the embedding `i` of `V`, is the generic extension `V[G]`: `V` is a
transitive class of `W`, the image of `G` is a set `g` of `W`, and `W` is the only transitive class
of `W` that contains `V` and `g` and satisfies ZFC. -/
structure IsGenExt [IsZFC V] (G : Set V) (W : Type u) [L.Structure W] (i : V → W) : Prop where
  mem_iff : ∀ x y, i x ∈ i y ↔ x ∈ y
  trans : ∀ x w, w ∈ i x → ∃ y, w = i y
  minimal : ∃ g : W, (∀ w, w ∈ g ↔ ∃ p, p ∈ G ∧ w = i p) ∧
    ∀ N : W → Prop, (∀ x y, N x → y ∈ x → N y) → (∀ x, N (i x)) → N g →
      IsZFC (classSub N) → ∀ w, N w

end

section

variable {V : Type u} [L.Structure V] [IsZF V]

open Classical in
/-- Recursion on the natural numbers. -/
noncomputable def natRec (a : V) (H : V → V → V) (n : V) : V :=
  recV (fun n g => if n = ∅ then a else H (sUnion n) (app g (sUnion n))) n

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The double of a number. -/
noncomputable def dbl (k : V) : V := natRec ∅ (fun _ r => succ (succ r)) k

end

section

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- `C` is closed and unbounded in the limit ordinal `l`. -/
def IsClub (l C : V) : Prop := C ⊆ l ∧ (∀ α, α ∈ l → ∃ β, β ∈ C ∧ α ∈ β) ∧
  ∀ α, α ∈ l → (∃ β, β ∈ α) → (∀ β, β ∈ α → ∃ γ, γ ∈ C ∧ γ ∈ α ∧ β ∈ γ) → α ∈ C

end

section

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The set `A` is nowhere stationary up to `δ`. -/
def NowhereStat (δ A : V) : Prop := ∀ μ, IsReg μ → μ ⊆ δ → ¬ StatO μ (A ∩ μ)

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The number `2^m (2n + 1)`, a code of the pair of `m` and `n`. -/
noncomputable def pr (m n : V) : V := natRec (succ (dbl n)) (fun _ r => dbl r) m

/-- The hereditarily finite set with the number `n`: `hfe 0 = ∅` and
`hfe (pr m k) = {hfe m} ∪ hfe k`. -/
noncomputable def hfe (n : V) : V := recV (fun n g => sep (ran g ∪ sUnion (ran g)) fun x =>
  ∃ m k, m ∈ (omega : V) ∧ k ∈ (omega : V) ∧ n = pr m k ∧ (x = app g m ∨ x ∈ app g k)) n

/-- `z` is the only element of `V_α` for which the formula with the number `n` holds in `(V_α, ∈)`
at `P`, `β` and `z`. -/
def IsDefAt (α β n P z : V) : Prop :=
  P ∈ Vs α ∧ z ∈ Vs α ∧ β ∈ Vs α ∧ ∀ y, y ∈ Vs α → (y = z ↔ sq ![P, β, y] ∈ Sat (Vs α) (hfe n))

/-- The set `z` is ordinal definable from `P`. -/
def IsOD (P z : V) : Prop := ∃ α β n, IsOrd α ∧ IsOrd β ∧ n ∈ (omega : V) ∧ IsDefAt α β n P z

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

/-- The set `z` is hereditarily ordinal definable from `P`. -/
def HD (P z : V) : Prop := ∀ u, u ∈ tc (upair z z) → IsOD P u

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZF V]

/-- The set `D` is a dense set of conditions of `(P, R)`. -/
def DenseIn (D P R : V) : Prop := (∀ d, d ∈ D → d ∈ P) ∧ ∀ p, p ∈ P → ∃ d, d ∈ D ∧ Le P R d p

/-- The conditions `p` and `q` are compatible. -/
def Compat (P R p q : V) : Prop := ∃ r, Le P R r p ∧ Le P R r q

/-- `Γ` is a self-inverse automorphism modulo equivalence of the poset `(D, R)`. -/
structure IsSelfInv (D R Γ : V) : Prop where
  func : IsFunc Γ D D
  mono : ∀ q p, Le D R q p → Le D R (app Γ q) (app Γ p)
  le_inv : ∀ p, p ∈ D → Le D R p (app Γ (app Γ p))
  inv_le : ∀ p, p ∈ D → Le D R (app Γ (app Γ p)) p

/-- The poset `(P, R)` is homogeneous modulo equivalence. -/
def IsHomog (P R : V) : Prop := ∀ p q, p ∈ P → q ∈ P → ∃ D Γ p',
  DenseIn D P R ∧ IsSelfInv D R Γ ∧ p' ∈ D ∧ Le P R p' p ∧ Compat P R (app Γ p') q

end
end SetModel

/-! ### Theorems -/

namespace HODSupercompactnessChallenge

open SetModel

/-- Over a countable model every condition `p` of a poset belongs to a generic filter `G`, and the
extension `V[G]` exists. -/
theorem exists_genExt {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {P R p : V}
    (hP : IsPoset P R) (hp : p ∈ P) : ∃ G : Set V, IsGen P R G ∧ p ∈ G ∧
      ∃ (W : Type u) (_ : L.Structure W) (_ : IsZFC W) (i : V → W), IsGenExt G W i := by
  sorry

/-- Two generic extensions by the same filter are isomorphic over the ground model. -/
theorem genExt_unique {V : Type u} [L.Structure V] [IsZFC V] {P R : V} {G : Set V}
    (hP : IsPoset P R) (hG : IsGen P R G) {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W]
    [IsZFC U] {i : V → W} {k : V → U} (hi : IsGenExt G W i) (hk : IsGenExt G U k) :
    ∃ e : W ≃[L] U, ∀ x, e (i x) = k x := by
  sorry

/-- **Lemma** (`Lemma: Almost Homogeneity`). Let `(P, R)` be homogeneous modulo equivalence. Any two
generic extensions of `V` by `(P, R)` satisfy the same formulas about elements of `V`. -/
theorem almostHomogeneity {V : Type u} [L.Structure V] [IsZFC V] {P R : V} (hP : IsPoset P R)
    (h : IsHomog P R) {G H : Set V} (hG : IsGen P R G) (hH : IsGen P R H) {W U : Type u}
    [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U] {i : V → W} {k : V → U}
    (hi : IsGenExt G W i) (hk : IsGenExt H U k) {n : ℕ} (φ : L.BoundedFormula Empty n)
    (x : Fin n → V) :
    φ.Realize Empty.elim (fun m => i (x m)) ↔ φ.Realize Empty.elim fun m => k (x m) := by
  sorry

/-- **Lemma** (`lemma:HODincluded`). Let `(P, R)` be an ordinal definable poset that is homogeneous
modulo equivalence. Every element of the HOD of a generic extension `V[G]` is an element of the HOD
of `V`. -/
theorem hod_included {V : Type u} [L.Structure V] [IsZFC V] {P R : V} (hP : IsPoset P R)
    (h : IsHomog P R) (hPd : IsOD ∅ P) (hRd : IsOD ∅ R) {G : Set V} (hG : IsGen P R G)
    {W : Type u} [L.Structure W] [IsZFC W] {i : V → W} (hi : IsGenExt G W i) {x : W}
    (hx : HD ∅ x) : ∃ y, HD ∅ y ∧ i y = x := by
  sorry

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
        ∀ α, α ∈ A → μ ∈ app C α → IsClub μ (app C α ∩ μ) := by
  sorry

end HODSupercompactnessChallenge
