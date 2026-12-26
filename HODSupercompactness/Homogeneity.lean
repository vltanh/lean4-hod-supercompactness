module

public import SetModel.Forcing.GenericExtension
public import SetModel.Forcing.Iteration
public import SetModel.Forcing.Transfer
public import SetModel.Forcing.UniformRelation
public import SetModel.Forcing.Ordinals
public import SetModel.OrdinalDefinability.HOD
public import SetModel.SetTheory.LargeCardinals
public import SetModel.SetTheory.ModelsOfZFC

/-!
# Homogeneity modulo equivalence

Section 2.2 of the paper. A self-inverse automorphism modulo equivalence of a poset `(D, R)` is an
order-preserving map `Γ : D → D` with `p ≤ Γ(Γ(p)) ≤ p`. A poset `(P, R)` is homogeneous modulo
equivalence if for all conditions `p` and `q` there are a dense set `D`, such a map `Γ` of `D`, and
a condition `p' ≤ p` in `D` for which `Γ(p')` and `q` are compatible.

A subset `D` of `P` is a poset with the relation `R`: the order `Le D R` is the order `Le P R`
between elements of `D`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-! ### Definitions -/

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The set `D` is a dense set of conditions of `(P, R)`. -/
def DenseIn (D P R : V) : Prop := (∀ d, d ∈ D → d ∈ P) ∧ ∀ p, p ∈ P → ∃ d, d ∈ D ∧ Le P R d p

/-- The conditions `p` and `q` are compatible. -/
def Compat (P R p q : V) : Prop := ∃ r, Le P R r p ∧ Le P R r q

/-- `Γ` is a dense embedding of `(P, R)` in `(Q, S)`: it preserves the order and incompatibility,
and its image is dense. -/
structure IsDenseEmb (P R Q S Γ : V) : Prop where
  func : IsFunc Γ P Q
  mono : ∀ q p, Le P R q p → Le Q S (app Γ q) (app Γ p)
  compat : ∀ p q, p ∈ P → q ∈ P → Compat Q S (app Γ p) (app Γ q) → Compat P R p q
  dense : ∀ q, q ∈ Q → ∃ p, p ∈ P ∧ Le Q S (app Γ p) q

/-- `Γ` is a self-inverse automorphism modulo equivalence of the poset `(D, R)`. -/
structure IsSelfInv (D R Γ : V) : Prop where
  func : IsFunc Γ D D
  mono : ∀ q p, Le D R q p → Le D R (app Γ q) (app Γ p)
  le_inv : ∀ p, p ∈ D → Le D R p (app Γ (app Γ p))
  inv_le : ∀ p, p ∈ D → Le D R (app Γ (app Γ p)) p

/-- The poset `(P, R)` is homogeneous modulo equivalence. -/
def IsHomog (P R : V) : Prop := ∀ p q, p ∈ P → q ∈ P → ∃ D Γ p',
  DenseIn D P R ∧ IsSelfInv D R Γ ∧ p' ∈ D ∧ Le P R p' p ∧ Compat P R (app Γ p') q

end Defs

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {P R D Γ p q : V} {G : Set V}

theorem Le.of_subset (h : Le D R q p) (hD : ∀ d, d ∈ D → d ∈ P) : Le P R q p :=
  ⟨hD _ h.1, hD _ h.2.1, h.2.2⟩

theorem IsPoset.subset (hP : IsPoset P R) (hD : ∀ d, d ∈ D → d ∈ P) (hne : ∃ d, d ∈ D) :
    IsPoset D R :=
  ⟨hne, fun p hp => ⟨hp, hp, (hP.refl (hD p hp)).2.2⟩, fun _ _ _ hpq hqr =>
    ⟨hpq.1, hqr.2.1, (hP.trans (hpq.of_subset hD) (hqr.of_subset hD)).2.2⟩⟩

/-- The preimage of a generic filter under a dense embedding is a generic filter. -/
theorem IsDenseEmb.isGen {Q S : V} (hP : IsPoset P R) (hQ : IsPoset Q S)
    (h : IsDenseEmb P R Q S Γ) (hG : IsGen Q S G) : IsGen P R {p | p ∈ P ∧ app Γ p ∈ G} := by
  have hmeets : ∀ E : V, (∀ p, p ∈ P → ∃ d, d ∈ E ∧ Le P R d p) →
      ∃ d, d ∈ E ∧ d ∈ P ∧ app Γ d ∈ G := fun E hE => by
    obtain ⟨e, he, heG⟩ := hG.meets
        (sep Q fun q => ∃ d, d ∈ E ∧ d ∈ P ∧ Le Q S q (app Γ d)) fun q hq => by
      obtain ⟨p, hp, hpq⟩ := h.dense q hq
      obtain ⟨d, hd, hdp⟩ := hE p hp
      have h1 := h.func.app_mem hdp.1
      exact ⟨app Γ d, (mem_sep (by prove_def)).2 ⟨h1, d, hd, hdp.1, hQ.refl h1⟩,
        hQ.trans (h.mono _ _ hdp) hpq⟩
    obtain ⟨-, d, hd, hdP, hed⟩ := (mem_sep (by prove_def)).1 he
    exact ⟨d, hd, hdP, hG.up _ _ heG hed⟩
  refine ⟨fun p hp => hp.1, fun p q hp hpq => ⟨hpq.2.1, hG.up _ _ hp.2 (h.mono _ _ hpq)⟩,
    fun p q hp hq => ?_, hmeets⟩
  obtain ⟨r, hr, hrP, hrG⟩ := hmeets
      (sep P fun r => (Le P R r p ∧ Le P R r q) ∨ ¬ Compat P R r p ∨ ¬ Compat P R r q)
      fun a ha => by
    by_cases h1 : Compat P R a p
    · obtain ⟨b, hb1, hb2⟩ := h1
      by_cases h2 : Compat P R b q
      · obtain ⟨c, hc1, hc2⟩ := h2
        exact ⟨c, (mem_sep (by unfold Compat; prove_def)).2
          ⟨hc1.1, .inl ⟨hP.trans hc1 hb2, hc2⟩⟩, hP.trans hc1 hb1⟩
      · exact ⟨b, (mem_sep (by unfold Compat; prove_def)).2 ⟨hb1.1, .inr (.inr h2)⟩, hb1⟩
    · exact ⟨a, (mem_sep (by unfold Compat; prove_def)).2 ⟨ha, .inr (.inl h1)⟩, hP.refl ha⟩
  have hc : ∀ {a}, a ∈ P → app Γ a ∈ G → Compat P R r a := fun {a} ha haG =>
    let ⟨u, _, h1, h2⟩ := hG.dir _ _ hrG haG
    h.compat r a hrP ha ⟨u, h1, h2⟩
  obtain ⟨-, h1 | h1 | h1⟩ := (mem_sep (by unfold Compat; prove_def)).1 hr
  · exact ⟨r, ⟨hrP, hrG⟩, h1⟩
  · exact (h1 (hc hp.1 hp.2)).elim
  · exact (h1 (hc hq.1 hq.2)).elim

/-- **Lemma** (`Lemma: Self-Inverse Auto mod Equiv is DEmb`). A self-inverse automorphism modulo
equivalence is a dense embedding. -/
theorem IsSelfInv.isDenseEmb (hD : IsPoset D R) (h : IsSelfInv D R Γ) :
    IsDenseEmb D R D R Γ where
  func := h.func
  mono := h.mono
  compat p q hp hq := fun ⟨r, h1, h2⟩ => ⟨app Γ r, hD.trans (h.mono _ _ h1) (h.inv_le p hp),
    hD.trans (h.mono _ _ h2) (h.inv_le q hq)⟩
  dense q hq := ⟨app Γ q, h.func.app_mem hq, h.inv_le q hq⟩

/-- **Lemma** (`Lemma: Self-Inverse Auto mod Equiv gives Generic`), first part: the preimage of a
generic filter is the upward closure of its image. -/
theorem IsSelfInv.preimage_eq (hD : IsPoset D R) (h : IsSelfInv D R Γ) (hG : IsGen D R G) :
    {q | q ∈ D ∧ app Γ q ∈ G} = {q | ∃ p, p ∈ G ∧ Le D R (app Γ p) q} := by
  ext q
  constructor
  · rintro ⟨hq, hqG⟩
    exact ⟨_, hqG, h.inv_le q hq⟩
  · rintro ⟨p, hp, hpq⟩
    exact ⟨hpq.2.1, hG.up _ _ hp (hD.trans (h.le_inv p (hG.subset p hp)) (h.mono _ _ hpq))⟩

/-- **Lemma** (`Lemma: Self-Inverse Auto mod Equiv gives Generic`), second part: the preimage of a
generic filter is a generic filter. -/
theorem IsSelfInv.isGen (hD : IsPoset D R) (h : IsSelfInv D R Γ) (hG : IsGen D R G) :
    IsGen D R {q | q ∈ D ∧ app Γ q ∈ G} :=
  (h.isDenseEmb hD).isGen hD hD hG

/-! ### Dense sets -/

/-- The trace of a generic filter on a dense set is a generic filter. -/
theorem IsGen.inter_dense (hP : IsPoset P R) (hD : DenseIn D P R) (hG : IsGen P R G) :
    IsGen D R {d | d ∈ D ∧ d ∈ G} where
  subset d hd := hd.1
  up p q hp hpq := ⟨hpq.2.1, hG.up _ _ hp.2 (hpq.of_subset hD.1)⟩
  dir p q hp hq := by
    obtain ⟨r, hr, h1, h2⟩ := hG.dir _ _ hp.2 hq.2
    obtain ⟨d, hd, hdG⟩ := hG.meets (sep D fun d => Le P R d r ∨ ¬ Compat P R d r) fun a ha => by
      by_cases hc : Compat P R a r
      · obtain ⟨b, hb1, hb2⟩ := hc
        obtain ⟨d, hd, hdb⟩ := hD.2 b hb1.1
        exact ⟨d, (mem_sep (by unfold Compat; prove_def)).2 ⟨hd, .inl (hP.trans hdb hb2)⟩,
          hP.trans hdb hb1⟩
      · obtain ⟨d, hd, hda⟩ := hD.2 a ha
        exact ⟨d, (mem_sep (by unfold Compat; prove_def)).2 ⟨hd, .inr fun ⟨b, hb1, hb2⟩ =>
          hc ⟨b, hP.trans hb1 hda, hb2⟩⟩, hda⟩
    obtain ⟨hdD, h3 | h3⟩ := (mem_sep (by unfold Compat; prove_def)).1 hd
    · exact ⟨d, ⟨hdD, hdG⟩, ⟨hdD, hp.1, (hP.trans h3 h1).2.2⟩, hdD, hq.1, (hP.trans h3 h2).2.2⟩
    · obtain ⟨b, -, hb⟩ := hG.dir _ _ hdG hr
      exact (h3 ⟨b, hb⟩).elim
  meets E hE := by
    obtain ⟨d, hd, hdG⟩ := hG.meets (E ∩ D) fun p hp => by
      obtain ⟨d, hd, hdp⟩ := hD.2 p hp
      obtain ⟨e, he, hed⟩ := hE d hd
      exact ⟨e, mem_inter.2 ⟨he, hed.1⟩, hP.trans (hed.of_subset hD.1) hdp⟩
    obtain ⟨h1, h2⟩ := mem_inter.1 hd
    exact ⟨d, h1, h2, hdG⟩

/-- The upward closure of a generic filter on a dense set is a generic filter. -/
theorem IsGen.of_dense (hP : IsPoset P R) (hD : DenseIn D P R) {K : Set V} (hK : IsGen D R K) :
    IsGen P R {p | ∃ d, d ∈ K ∧ Le P R d p} where
  subset := fun _ ⟨_, _, h⟩ => h.2.1
  up := fun _ _ ⟨d, hd, h⟩ hpq => ⟨d, hd, hP.trans h hpq⟩
  dir := fun p q ⟨d, hd, h⟩ ⟨e, he, h'⟩ => by
    obtain ⟨r, hr, h1, h2⟩ := hK.dir _ _ hd he
    exact ⟨r, ⟨r, hr, hP.refl (hD.1 _ h1.1)⟩, hP.trans (h1.of_subset hD.1) h,
      hP.trans (h2.of_subset hD.1) h'⟩
  meets E hE := by
    obtain ⟨d, hd, hdK⟩ := hK.meets (sep D fun d => ∃ e, e ∈ E ∧ Le P R d e) fun p hp => by
      obtain ⟨e, he, hep⟩ := hE p (hD.1 p hp)
      obtain ⟨d, hd, hde⟩ := hD.2 e hep.1
      exact ⟨d, (mem_sep (by prove_def)).2 ⟨hd, e, he, hde⟩, hd, hp, (hP.trans hde hep).2.2⟩
    obtain ⟨-, e, he, hde⟩ := (mem_sep (by prove_def)).1 hd
    exact ⟨e, he, d, hdK, hde⟩

end ZF

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- Two filters that are images of each other under relations of the ground model give the same
generic extension. -/
theorem IsGenExt.of_rel {G H : Set V} {S T : V} {W : Type u} [L.Structure W] [IsZFC W] {i : V → W}
    (h : IsGenExt G W i) (h1 : ∀ q, q ∈ H ↔ ∃ p, p ∈ G ∧ opair p q ∈ S)
    (h2 : ∀ p, p ∈ G ↔ ∃ q, q ∈ H ∧ opair q p ∈ T) : IsGenExt H W i := by
  obtain ⟨g, hg, hmin⟩ := h.minimal
  let E : EndEmb V W := h.emb
  have hE : ∀ x, E x = i x := fun _ => rfl
  have key : ∀ (Z : V) (A B : Set V) (a w : W), (∀ q, q ∈ B ↔ ∃ p, p ∈ A ∧ opair p q ∈ Z) →
      (∀ w, w ∈ a ↔ ∃ p, p ∈ A ∧ w = i p) →
      ((∃ u, u ∈ a ∧ opair u w ∈ E Z) ↔ ∃ q, q ∈ B ∧ w = i q) := by
    intro Z A B a w hAB ha
    constructor
    · rintro ⟨u, hu, h3⟩
      obtain ⟨p, hp, rfl⟩ := (ha u).1 hu
      obtain ⟨x, y, h4, h5, rfl⟩ := E.opair_mem.1 h3
      obtain rfl := E.inj h5
      exact ⟨y, (hAB y).2 ⟨p, hp, h4⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, hp, h3⟩ := (hAB q).1 hq
      exact ⟨i p, (ha _).2 ⟨p, hp, rfl⟩, E.opair_mem.2 ⟨p, q, h3, rfl, rfl⟩⟩
  refine ⟨h.mem_iff, h.trans, sep (ran (E S)) fun w => ∃ u, u ∈ g ∧ opair u w ∈ E S,
    fun w => ?_, fun N hN hV hgN hZ => ?_⟩
  · rw [mem_sep (by prove_def), ← key S G H g w h1 hg]
    exact ⟨fun h3 => h3.2, fun ⟨u, hu, h3⟩ => ⟨mem_ran.2 ⟨u, h3⟩, u, hu, h3⟩⟩
  · set g' : W := sep (ran (E S)) fun w => ∃ u, u ∈ g ∧ opair u w ∈ E S with hg'
    have hg1 : ∀ w, w ∈ g' ↔ ∃ q, q ∈ H ∧ w = i q := fun w => by
      rw [hg', mem_sep (by prove_def), ← key S G H g w h1 hg]
      exact ⟨fun h3 => h3.2, fun ⟨u, hu, h3⟩ => ⟨mem_ran.2 ⟨u, h3⟩, u, hu, h3⟩⟩
    refine hmin N hN hV ?_ hZ
    let c : EndEmb (classSub N) W := classEmb hN
    let T' : classSub N := ⟨i T, hV T⟩
    let b : classSub N := sep (ran T') fun w => ∃ u, u ∈ (⟨g', hgN⟩ : classSub N) ∧ opair u w ∈ T'
    have hb : c b = g := SetModel.ext fun w => by
      rw [hg, ← key T H G g' w h2 hg1, c.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨-, u, hu, h3⟩ := (mem_sep (by prove_def)).1 hx
        exact ⟨c u, c.mem_iff.2 hu, by
          have := c.mem_iff.2 h3
          rwa [c.map_opair] at this⟩
      · rintro ⟨u, hu, h3⟩
        obtain ⟨x, y, h4, rfl, rfl⟩ := (c.opair_mem (r := T')).1 h3
        exact ⟨y, (mem_sep (by prove_def)).2 ⟨mem_ran.2 ⟨x, h4⟩, x, c.mem_iff.1 hu, h4⟩, rfl⟩
    rw [← hb]; exact b.property

/-! ### The homogeneity lemma -/

/-- Two filters that are images of each other under relations of the ground model have generic
extensions with the same true formulas about elements of the ground model. -/
theorem Generic.realize_iff_of_rel {ℙ : ForcingNotion V} (G H : Generic ℙ) {S T : V}
    (h1 : ∀ q, q ∈ H ↔ ∃ p, p ∈ G ∧ opair p q ∈ S) (h2 : ∀ p, p ∈ G ↔ ∃ q, q ∈ H ∧ opair q p ∈ T)
    {n : ℕ} (φ : L.BoundedFormula Empty n) (x : Fin n → V) :
    φ.Realize Empty.elim (fun i => G.val (chk (x i))) ↔
      φ.Realize Empty.elim fun i => H.val (chk (x i)) := by
  obtain ⟨e, he⟩ := (G.isGenExt.of_rel (H := H.carrier) h1 h2).exists_equiv
  have h3 := StrongHomClass.realize_boundedFormula e φ (v := Empty.elim)
    (xs := fun i => H.val (chk (x i)))
  rw [← h3]
  refine iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) (funext fun i => ?_))
  exact (he (x i)).symm

/-- `Lemma: Almost Homogeneity` over a countable model. -/
theorem IsHomog.forces_iff_countable [Countable V] {P R : V} (hP : IsPoset P R) (h : IsHomog P R)
    {n : ℕ} (φ : L.BoundedFormula Empty n) (x : Fin n → V) {p : V} (hp : p ∈ P) :
    Forces P R φ p (fun i => chk (x i)) ↔ ∀ q, q ∈ P → Forces P R φ q fun i => chk (x i) := by
  refine ⟨fun hφ q₀ hq₀ => ?_, fun h => h p hp⟩
  by_contra hcon
  obtain ⟨q, hq, hqφ⟩ : ∃ q, Le P R q q₀ ∧ Forces P R ∼φ q fun i => chk (x i) := by
    by_contra h1
    push Not at h1
    refine hcon (.of_dense hP hq₀ fun r hr => ?_)
    by_contra h2
    push Not at h2
    exact h1 r hr ⟨hr.1, h2⟩
  obtain ⟨D, Γ, p', hD, hΓ, hp', hpp, r, hr1, hr2⟩ := h p q hp hq.1
  let ℙ : ForcingNotion V := ⟨P, R, hP⟩
  have hDP : IsPoset D R := hP.subset hD.1 ⟨p', hp'⟩
  -- a filter `H` with `Γ(p')` and `q`, its trace `K` on `D`, and the preimage `K'` of `K`
  obtain ⟨H, hH⟩ := exists_generic ℙ hr1.1
  have hK := H.isGen.inter_dense hP hD
  have hK' := (hΓ.isDenseEmb hDP).isGen hDP hDP hK
  let G : Generic ℙ := (hK'.of_dense hP hD : IsGen ℙ.P ℙ.R _).generic
  have hG : ∀ a, a ∈ G ↔ ∃ d, (d ∈ D ∧ app Γ d ∈ D ∧ app Γ d ∈ H) ∧ Le P R d a := fun a => Iff.rfl
  have hpG : p ∈ G := (hG p).2 ⟨p', ⟨hp', hΓ.func.app_mem hp', H.up hH hr1⟩, hpp⟩
  -- each of `G` and `H` is the image of the other under a relation of the ground model
  let S : V := sep (prod P P) fun z => ∃ a b d, z = opair a b ∧ d ∈ D ∧ Le P R a d ∧
    Le P R (app Γ d) b
  have hS : ∀ a b, opair a b ∈ S ↔ ∃ d, d ∈ D ∧ Le P R a d ∧ Le P R (app Γ d) b := fun a b => by
    rw [mem_sep (by prove_def)]
    constructor
    · rintro ⟨-, a', b', d, h1, h2⟩
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
      exact ⟨d, h2⟩
    · rintro ⟨d, h1, h2, h3⟩
      exact ⟨opair_mem_prod.2 ⟨h2.1, h3.2.1⟩, a, b, d, rfl, h1, h2, h3⟩
  have h1 : ∀ b, b ∈ G ↔ ∃ a, a ∈ H ∧ opair a b ∈ S := fun b => by
    rw [hG]
    constructor
    · rintro ⟨d, ⟨hd, h3, h4⟩, h5⟩
      exact ⟨app Γ d, h4, (hS _ _).2 ⟨app Γ d, h3, hP.refl (hD.1 _ h3),
        hP.trans ((hΓ.inv_le d hd).of_subset hD.1) h5⟩⟩
    · rintro ⟨a, ha, h3⟩
      obtain ⟨d, hd, h4, h5⟩ := (hS _ _).1 h3
      have h6 := hΓ.func.app_mem hd
      exact ⟨app Γ d, ⟨h6, hΓ.func.app_mem h6,
        H.up (H.up ha h4) ((hΓ.le_inv d hd).of_subset hD.1)⟩, h5⟩
  have h2 : ∀ b, b ∈ H ↔ ∃ a, a ∈ G ∧ opair a b ∈ S := fun b => by
    constructor
    · intro hb
      obtain ⟨d, hd, hdH, hdb⟩ : ∃ d, d ∈ D ∧ d ∈ H ∧ Le P R d b := by
        obtain ⟨d, hd, h3, h4⟩ := H.meets_below (D := fun d => d ∈ D) (by prove_def) hb
          fun q hq => (hD.2 q hq.1).imp fun d hd => ⟨hd.2, hd.1⟩
        exact ⟨d, h4, hd, h3⟩
      have h6 := hΓ.func.app_mem hd
      refine ⟨app Γ d, (hG _).2 ⟨app Γ d, ⟨h6, hΓ.func.app_mem h6,
        H.up hdH ((hΓ.le_inv d hd).of_subset hD.1)⟩, hP.refl (hD.1 _ h6)⟩, (hS _ _).2
          ⟨app Γ d, h6, hP.refl (hD.1 _ h6), hP.trans ((hΓ.inv_le d hd).of_subset hD.1) hdb⟩⟩
    · rintro ⟨a, ha, h3⟩
      obtain ⟨c, ⟨hc, h4, h5⟩, h6⟩ := (hG a).1 ha
      obtain ⟨d, hd, h7, h8⟩ := (hS _ _).1 h3
      have h9 : Le D R c d := ⟨hc, hd, (hP.trans h6 h7).2.2⟩
      exact H.up (H.up h5 ((hΓ.mono _ _ h9).of_subset hD.1)) h8
  have h3 := (G.realize_iff φ _).2 ⟨p, hpG, hφ⟩
  rw [← H.realize_iff_of_rel G h1 h2 φ x] at h3
  exact BoundedFormula.realize_not.1 ((H.realize_iff ∼φ _).2 ⟨q, H.up hH hr2, hqφ⟩) h3

/-! ### Uncountable models and HOD -/

omit [IsZFC V] in
theorem isSelfInv_iff [IsZF V] {D R Γ : V} : IsSelfInv D R Γ ↔ IsFunc Γ D D ∧
    (∀ q p, Le D R q p → Le D R (app Γ q) (app Γ p)) ∧
    (∀ p, p ∈ D → Le D R p (app Γ (app Γ p))) ∧ ∀ p, p ∈ D → Le D R (app Γ (app Γ p)) p :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

theorem UP.isHomog : UP.{u} fun _ (c : Fin 2 → _) => IsHomog (c 0) (c 1) := by
  unfold IsHomog DenseIn Compat; simp only [isSelfInv_iff]; unfold Le; prove_up

theorem UP.isPoset : UP.{u} fun _ (c : Fin 2 → _) => IsPoset (c 0) (c 1) := by
  unfold IsPoset Le; prove_up

/-- A finite family of elements of `V` lies in a countable elementary submodel. -/
theorem exists_countable_elem {k : ℕ} (a : Fin k → V) : ∃ (S : Type u) (_ : L.Structure S)
    (_ : IsZFC S) (_ : Countable S) (e : S ↪ₑ[L] V) (b : Fin k → S), ∀ i, e (b i) = a i := by
  have hinf : Infinite V := infinite_of_isZF
  obtain ⟨S, hS, hcard⟩ := exists_elementarySubstructure_card_eq L (Set.range a)
    Cardinal.aleph0.{u} le_rfl
    (by rw [Cardinal.lift_id, Cardinal.lift_id]; exact (Set.countable_range a).le_aleph0)
    (by simpa using card_L_le) (by simp)
  have hc : Countable S := by
    rw [← Cardinal.mk_le_aleph0_iff]
    simpa using hcard.le
  have hZ : IsZFC S := by
    have h1 : V ⊨ ZFC := models_ZFC
    have : S ⊨ ZFC := S.theory_model
    infer_instance
  exact ⟨S, inferInstance, hZ, hc, S.subtype, fun i => ⟨a i, hS ⟨i, rfl⟩⟩, fun i => rfl⟩

/-- **Lemma** (`Lemma: Almost Homogeneity`). Let `(P, R)` be homogeneous modulo equivalence. If one
condition forces a statement about elements of the ground model, then every condition forces it.

Departure from the paper: the paper transfers the forcing relation along the dense embedding `Γ`.
Here `Γ` maps a generic filter that contains `q` to one that contains `p`, over a countable
elementary submodel, and the two filters have the same generic extension. -/
theorem IsHomog.forces_iff {P R : V} (hP : IsPoset P R) (h : IsHomog P R)
    {n : ℕ} (φ : L.BoundedFormula Empty n) (x : Fin n → V) {p : V} (hp : p ∈ P) :
    Forces P R φ p (fun i => chk (x i)) ↔ ∀ q, q ∈ P → Forces P R φ q fun i => chk (x i) := by
  refine ⟨fun hφ q hq => ?_, fun h => h p hp⟩
  obtain ⟨S, _, _, _, e, b, hb⟩ := exists_countable_elem (Fin.append ![P, R, p, q] x)
  have hP' : e (b (Fin.castAdd n 0)) = P := by rw [hb]; simp
  have hR' : e (b (Fin.castAdd n 1)) = R := by rw [hb]; simp
  have hp' : e (b (Fin.castAdd n 2)) = p := by rw [hb]; simp
  have hq' : e (b (Fin.castAdd n 3)) = q := by rw [hb]; simp
  have hx' : ∀ i, e (chk (b (Fin.natAdd 4 i))) = chk (x i) := fun i => by
    have h1 := (UT.chk (f := fun _ c => c 0) (.var 0) : UP.{u} fun A (c : Fin 2 → A) =>
      c (Fin.last 1) = chk (Fin.init c 0)).map_iff e
        ![b (Fin.natAdd 4 i), chk (b (Fin.natAdd 4 i))]
    have h2 := h1.2 rfl
    refine Eq.trans h2 (congrArg chk ?_)
    refine Eq.trans (hb _) (by simp)
  have hmem : ∀ {y z : S}, e y ∈ e z → y ∈ z := fun {y z} hyz => by
    have h1 := (UP.mem (.var 0) (.var 1) : UP.{u} fun A (c : Fin 2 → A) => c 0 ∈ c 1).map_iff e
      ![y, z]
    exact h1.1 hyz
  have h1 := UP.isPoset.map_iff e ![b (Fin.castAdd n 0), b (Fin.castAdd n 1)]
  have h2 := UP.isHomog.map_iff e ![b (Fin.castAdd n 0), b (Fin.castAdd n 1)]
  have h3 : IsPoset (b (Fin.castAdd n 0)) (b (Fin.castAdd n 1)) :=
    h1.1 (by simpa [hP', hR'] using hP)
  have h4 : IsHomog (b (Fin.castAdd n 0)) (b (Fin.castAdd n 1)) :=
    h2.1 (by simpa [hP', hR'] using h)
  have h5 := h4.forces_iff_countable h3 φ (fun i => b (Fin.natAdd 4 i))
    (p := b (Fin.castAdd n 2)) (hmem (by rw [hp', hP']; exact hp))
  have key : ∀ y, Forces (e (b (Fin.castAdd n 0))) (e (b (Fin.castAdd n 1))) φ (e y)
      (fun i => e (chk (b (Fin.natAdd 4 i)))) ↔ _ := fun y => forces_map e φ _ _ y _
  simp only [hP', hR', hx'] at key
  rw [← hq', key]
  exact h5.1 ((key _).1 (by rw [hp']; exact hφ)) _ (hmem (by rw [hq', hP']; exact hq))

/-- **Lemma** (`lemma:HODincluded`). Let `(P, R)` be an ordinal definable poset that is homogeneous
modulo equivalence. Every element of the HOD of a generic extension is an element of the HOD of
the ground model. -/
theorem IsHomog.hod_subset {ℙ : ForcingNotion V} (h : IsHomog ℙ.P ℙ.R) (hP : IsOD ∅ ℙ.P)
    (hR : IsOD ∅ ℙ.R) (G : Generic ℙ) {x : G.Ext} (hx : HD ∅ x) :
    ∃ y, HD ∅ y ∧ G.chkEmb y = x := by
  obtain ⟨ρ, hρ⟩ := G.exists_eq_chk_of_isOrd (isOrd_rk x)
  have hρ' : IsOrd ρ := G.chkEmb.isOrd_iff.1 (hρ ▸ isOrd_rk x)
  -- the hereditarily ordinal definable sets of `V` of rank at most the rank of `x`
  let Z : V := sep (Vs (succ ρ)) (HD ∅)
  have hZ : ∀ y, y ∈ Z ↔ y ∈ Vs (succ ρ) ∧ HD ∅ y := fun y => mem_sep (by prove_def)
  suffices key : ∀ z : G.Ext, HD ∅ z → rk z ∈ G.chkEmb (succ ρ) → z ∈ G.chkEmb Z by
    obtain ⟨y, hy, rfl⟩ := G.chkEmb.mem_map.1
      (key x hx (by rw [← hρ, G.chkEmb.mem_iff]; exact mem_succ.2 (.inr rfl)))
    exact ⟨y, ((hZ y).1 hy).2, rfl⟩
  refine mem_induction (by prove_def) fun z ih hz hzρ => ?_
  have hzZ : ∀ u, u ∈ z → u ∈ G.chkEmb Z := fun u hu => ih u hu (hz.mem hu)
    ((G.chkEmb.isOrd_iff.2 hρ'.succ).trans (rk_mem hu) hzρ)
  obtain ⟨α', β', n', hα', hβ', hn', hze⟩ := hz.isOD.exists_odc
  obtain ⟨α, rfl⟩ := G.exists_eq_chk_of_isOrd hα'
  obtain ⟨β, rfl⟩ := G.exists_eq_chk_of_isOrd hβ'
  obtain ⟨n, rfl⟩ := G.exists_eq_chk_of_isOrd (isOrd_of_mem_omega hn')
  have hα := G.chkEmb.isOrd_iff.1 hα'
  have hβ := G.chkEmb.isOrd_iff.1 hβ'
  have hn := G.chkEmb.isOrd_iff.1 (isOrd_of_mem_omega hn')
  -- one formula says that `w` is in the set with the given definition
  obtain ⟨χ, hχ⟩ : UP.{u} fun A (c : Fin 5 → A) => c 0 ∈ odc (c 1) (c 2) (c 3) (c 4) := by
    unfold odc; prove_up
  have hv : ∀ w, (fun i => G.val (chk (![w, ∅, α, β, n] i))) =
      ![G.chkEmb w, ∅, G.chkEmb α, G.chkEmb β, G.chkEmb n] := fun w => by
    funext i
    fin_cases i
    · rfl
    · exact G.chkEmb.map_empty
    · rfl
    · rfl
    · rfl
  have hw : ∀ w, G.chkEmb w ∈ z ↔
      ∀ q, q ∈ ℙ.P → Forces ℙ.P ℙ.R χ q fun i => chk (![w, ∅, α, β, n] i) := by
    intro w
    have h1 : G.chkEmb w ∈ z ↔
        χ.Realize Empty.elim fun i => G.val (chk (![w, ∅, α, β, n] i)) := by
      rw [hv, ← hχ ⟨G.Ext⟩]; exact iff_of_eq (congrArg _ hze)
    rw [h1, G.realize_iff]
    constructor
    · rintro ⟨p, hp, h2⟩; exact (h.forces_iff ℙ.isPoset χ _ (G.mem_P hp)).1 h2
    · intro h2; obtain ⟨p, hp⟩ := G.exists_mem; exact ⟨p, hp, h2 p (G.mem_P hp)⟩
  -- so `z` is the image of a set that is definable in `V` from `P`, `R` and ordinals
  let Φ : ∀ A : ZModel.{u}, (Fin 6 → A) → A → Prop := fun A c w =>
    ∀ q, q ∈ c 0 → Forces (c 0) (c 1) χ q fun i => chk (![w, c 2, c 3, c 4, c 5] i)
  have hΦ : UP.{u} fun A (c : Fin 7 → A) => Φ A (Fin.init c) (c (Fin.last 6)) := by
    refine UP.all (P := fun A c q => q ∈ Fin.init c 0 → Forces (Fin.init c 0) (Fin.init c 1) χ q
      fun i => chk (![c (Fin.last 6), Fin.init c 2, Fin.init c 3, Fin.init c 4, Fin.init c 5] i))
      (UP.imp (by prove_up) (UP.forces χ (.var _) (.var _) (.var _) fun i => ?_))
    fin_cases i <;> exact UT.chk (.var _)
  have hΦd : DP fun c : Fin 1 → V => Φ ⟨V⟩ ![ℙ.P, ℙ.R, ∅, α, β, n] (c 0) :=
    (hΦ.dp ⟨V⟩).fix ![ℙ.P, ℙ.R, ∅, α, β, n]
  let y : V := sep Z (Φ ⟨V⟩ ![ℙ.P, ℙ.R, ∅, α, β, n])
  have hy : ∀ w, w ∈ y ↔ w ∈ Z ∧ G.chkEmb w ∈ z := fun w =>
    (mem_sep hΦd).trans (and_congr_right fun _ => (hw w).symm)
  have hyz : G.chkEmb y = z := G.chkEmb.eq_of fun u => by
    constructor
    · intro hu
      obtain ⟨w, hwZ, rfl⟩ := G.chkEmb.mem_map.1 (hzZ u hu)
      exact ⟨w, (hy w).2 ⟨hwZ, hu⟩, rfl⟩
    · rintro ⟨w, h1, rfl⟩; exact ((hy w).1 h1).2
  have hyOD : IsOD ∅ y := IsOD.sep hΦ (fun i => by
      fin_cases i
      · exact hP
      · exact hR
      · exact .empty
      · exact .ord hα
      · exact .ord hβ
      · exact .ord hn) (HD.sep_Vs hρ'.succ).isOD
  rw [← hyz, G.chkEmb.mem_iff, hZ]
  refine ⟨(mem_Vs hρ'.succ).2 ?_, .of_subset hyOD fun w h1 => ((hZ w).1 ((hy w).1 h1).1).2⟩
  rwa [← G.chkEmb.mem_iff, G.chkEmb.map_rk, hyz]

end ZFC

end SetModel
