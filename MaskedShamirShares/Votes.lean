module

public import MaskedShamirShares.Shamir

/-!
# Masked shares and threshold tallying (Section 3 of the paper)

Voters `j : V` (finite) and wardens `i : ι` with points `x : ι → F`. Voter `j` picks a sharing
`f j` of `vote j` and publishes the masked shares `m j i = f j (x i) + w j i`, where `w j i` is
the mask known to voter `j` and warden `i` only. Warden `i` adds what it receives,
`r i = ∑ⱼ m j i`, strips its masks, `o i = r i − ∑ⱼ w j i = (∑ⱼ f j)(x i)`, and `θ` of these
values interpolate to the tally.

* Correctness: `unmasked_eq_share` (masks cancel), `correctness` (Prop. 2 of the paper).
* Masking hides the shares (Prop. 3): `hideEquiv`, `hide_masked`.
* Privacy of masked aggregation (Thm. 1): the bijection `viewEquiv`, counted by
  `coalition_full_view_privacy`; `T = ∅` is an outsider.
* Seed-derived shares (not in the paper): `sharing_existsUnique`, `masked_eq_zero`,
  `seed_full_view_privacy`.

Randomness is not modelled as a distribution. Privacy is stated by counting: for a fixed view,
the pairs `(f, w)` that explain it under `vote` are in bijection with those under any `vote'`
with the same tally, which is the paper's Corollary 3 once `(f, w)` is uniform.
-/

@[expose] public section

open Polynomial Finset Shamir

namespace Votes

variable {F : Type*} [Field F] {V ι : Type*}

/-! ## Masked shares (Defs. 2 and 3) -/

/-- Masked share `m j i = f j (x i) + w j i` posted by voter `j` for warden `i`. -/
def masked (x : ι → F) (f : V → F[X]) (w : V → ι → F) (j : V) (i : ι) : F :=
  (f j).eval (x i) + w j i

section Aggregation

variable [Fintype V]

/-- Sum `r i = ∑ⱼ m j i` of the masked shares received by warden `i`. -/
def received (x : ι → F) (f : V → F[X]) (w : V → ι → F) (i : ι) : F :=
  ∑ j, masked x f w j i

/-- Value `o i = r i − ∑ⱼ w j i` published by warden `i`. -/
def unmasked (x : ι → F) (f : V → F[X]) (w : V → ι → F) (i : ι) : F :=
  received x f w i - ∑ j, w j i

/-- Aggregate polynomial `∑ⱼ f j`. -/
noncomputable def aggregate (f : V → F[X]) : F[X] := ∑ j, f j

/-- The tally `∑ⱼ vote j`. -/
def tally (vote : V → F) : F := ∑ j, vote j

/-! ## Correctness (Lemma 3 and Prop. 2) -/

/-- Masks cancel: `o i` is the share at `x i` of the aggregate polynomial. -/
theorem unmasked_eq_share (x : ι → F) (f : V → F[X]) (w : V → ι → F) :
    unmasked x f w = share x (aggregate f) := by
  rw [aggregate, share_sum]
  funext i
  simp only [unmasked, received, masked, sum_add_distrib, add_sub_cancel_right,
    Finset.sum_apply, share]

/-- Shamir shares add: `∑ⱼ f j` is a sharing of the tally. -/
theorem aggregate_isSharing {θ : ℕ} {vote : V → F} {f : V → F[X]}
    (hf : ∀ j, IsSharing θ (vote j) (f j)) : IsSharing θ (tally vote) (aggregate f) :=
  isSharing_sum univ fun j _ => hf j

section Reconstruction

variable [DecidableEq ι]

/-- Prop. 2: for all sharings `f j` of `vote j`, all mask tables `w` and every set `S` of at
least `θ` wardens with distinct points, `(o i)_{i ∈ S}` interpolates at `0` to the tally. -/
theorem correctness {θ : ℕ} {vote : V → F} {f : V → F[X]} {x : ι → F} {S : Finset ι}
    (hf : ∀ j, IsSharing θ (vote j) (f j)) (w : V → ι → F) (hx : Set.InjOn x S)
    (hS : θ ≤ S.card) :
    reconstruct S x (unmasked x f w) = tally vote := by
  rw [unmasked_eq_share]
  exact Shamir.correctness (aggregate_isSharing hf) hx hS

end Reconstruction

end Aggregation

/-! ## Masking hides the shares (Prop. 3)

A masked share is a one-time pad of the share: translating the mask table by `s − s'` makes two
share tables `s, s'` produce the same masked table. -/

/-- `σ(w) = w + s − s'`, a bijection of mask tables. -/
def hideEquiv (s s' : V → ι → F) : (V → ι → F) ≃ (V → ι → F) := Equiv.addRight (s - s')

/-- `(s, w)` and `(s', σ(w))` give the same masked table. -/
theorem hide_masked (s s' w : V → ι → F) : s' + hideEquiv s s' w = s + w := by
  simp only [hideEquiv, Equiv.coe_addRight]
  abel

/-! ## Privacy of masked aggregation (Thm. 1)

A coalition `T` of wardens sees its own masks `wT` on `T`, every masked share `m` and every
published value `o`; an outsider is `T = ∅`. -/

section Privacy

variable [Fintype V]

/-- `E_T(vote)`: pairs `(f, w)` with each `f j` a sharing of `vote j` that produce the view
`(wT, m, o)` of coalition `T`. -/
def Explains (θ : ℕ) (x : ι → F) (T : Finset ι) (wT m : V → ι → F) (o : ι → F) (vote : V → F) :
    Set ((V → F[X]) × (V → ι → F)) :=
  {p | (∀ j, IsSharing θ (vote j) (p.1 j)) ∧ (∀ j, ∀ i ∈ T, p.2 j i = wT j i) ∧
    masked x p.1 p.2 = m ∧ unmasked x p.1 p.2 = o}

/-- The bijection of Thm. 1: with `dⱼ = vote' j − vote j`, add `dⱼ·Δ_T` to `f j` and
subtract `dⱼ·Δ_T(x i)` from `w j i`. Shares and masks on `T` are unchanged since `Δ_T` vanishes
there, the masked shares are unchanged, and the published values are unchanged because
`∑ⱼ dⱼ = 0`. -/
theorem shift_mem_explains {θ : ℕ} {x : ι → F} {T : Finset ι} (hT : T.card < θ)
    (hx0 : ∀ i ∈ T, x i ≠ 0) {wT m : V → ι → F} {o : ι → F} {vote vote' : V → F}
    (htally : tally vote = tally vote') {p : (V → F[X]) × (V → ι → F)}
    (hp : p ∈ Explains θ x T wT m o vote) :
    (fun j => p.1 j + (vote' j - vote j) • shift x T,
      fun j i => p.2 j i - (vote' j - vote j) * (shift x T).eval (x i)) ∈
      Explains θ x T wT m o vote' := by
  obtain ⟨hf, hw, hm, ho⟩ := hp
  refine ⟨fun j => ⟨?_, ?_⟩, fun j i hi => ?_, ?_, ?_⟩
  · exact (degreeLT F θ).add_mem (hf j).1 ((degreeLT F θ).smul_mem _ (shift_mem x hT))
  · simp only [eval_add, (hf j).2, eval_smul, shift_eval_zero hx0, smul_eq_mul, mul_one,
      add_sub_cancel]
  · simp only [shift_eval_node hi, mul_zero, sub_zero, hw j i hi]
  · rw [← hm]
    funext j i
    simp only [masked, eval_add, eval_smul, smul_eq_mul]
    ring
  · rw [← ho, unmasked_eq_share, unmasked_eq_share]
    congr 1
    simp only [aggregate, sum_add_distrib, ← Finset.sum_smul, sum_sub_distrib]
    rw [show ∑ j, vote' j - ∑ j, vote j = 0 from sub_eq_zero.mpr htally.symm, zero_smul, add_zero]

/-- `E_T(vote) ≃ E_T(vote')` whenever the tallies agree. -/
noncomputable def viewEquiv {θ : ℕ} {x : ι → F} {T : Finset ι} (hT : T.card < θ)
    (hx0 : ∀ i ∈ T, x i ≠ 0) {wT m : V → ι → F} {o : ι → F} {vote vote' : V → F}
    (htally : tally vote = tally vote') :
    Explains θ x T wT m o vote ≃ Explains θ x T wT m o vote' where
  toFun p := ⟨_, shift_mem_explains hT hx0 htally p.2⟩
  invFun p := ⟨_, shift_mem_explains hT hx0 htally.symm p.2⟩
  left_inv p := by
    ext1
    refine Prod.ext (funext fun j => ?_) (funext fun j => funext fun i => ?_)
    · simp only [add_assoc, ← add_smul, sub_add_sub_cancel, sub_self, zero_smul, add_zero]
    · simp only
      ring
  right_inv p := by
    ext1
    refine Prod.ext (funext fun j => ?_) (funext fun j => funext fun i => ?_)
    · simp only [add_assoc, ← add_smul, sub_add_sub_cancel, sub_self, zero_smul, add_zero]
    · simp only
      ring

/-- Thm. 1: fewer than `θ` wardens at nonzero points, seeing their masks, every masked share
and every published value, find every vote vector with the same tally explained by the same
number of `(f, w)` pairs. `T = ∅` is an outsider. -/
theorem coalition_full_view_privacy {θ : ℕ} {x : ι → F} {T : Finset ι} (hT : T.card < θ)
    (hx0 : ∀ i ∈ T, x i ≠ 0) (wT m : V → ι → F) (o : ι → F) {vote vote' : V → F}
    (htally : tally vote = tally vote') :
    Nat.card (Explains θ x T wT m o vote) = Nat.card (Explains θ x T wT m o vote') :=
  Nat.card_congr (viewEquiv hT hx0 htally)

end Privacy

/-! ## Seed-derived shares (not in the paper)

The voter does not sample `f`. For a set `Z` of `θ − 1` wardens she sets the share at `x i`,
`i ∈ Z`, to `−w j i`, so that the masked share `f j (x i) + w j i` is `0` and need not be
posted; `f j` is then the unique sharing of `vote j` with those values. -/

/-- A sharing of `v` whose shares on `Z` are the negated masks. -/
def IsSeedSharing (θ : ℕ) (x : ι → F) (Z : Finset ι) (v : F) (w : ι → F) (f : F[X]) : Prop :=
  IsSharing θ v f ∧ ∀ i ∈ Z, f.eval (x i) = -w i

section Unique

variable [DecidableEq ι]

/-- The sharing of `v` fixed by the masks on `Z`: the interpolant of `−w` on `Z`, corrected at
`0` by a multiple of `Δ_Z`. -/
noncomputable def seedSharing (x : ι → F) (Z : Finset ι) (v : F) (w : ι → F) : F[X] :=
  Lagrange.interpolate Z x (fun i => -w i) +
    (v - (Lagrange.interpolate Z x (fun i => -w i)).eval 0) • shift x Z

/-- Existence: needs only `|Z| < θ`. -/
theorem sharing_exists {θ : ℕ} {x : ι → F} {Z : Finset ι} (hx : Set.InjOn x Z)
    (hx0 : ∀ i ∈ Z, x i ≠ 0) (hZ : Z.card < θ) (v : F) (w : ι → F) :
    IsSeedSharing θ x Z v w (seedSharing x Z v w) := by
  refine ⟨⟨(degreeLT F θ).add_mem ?_ ((degreeLT F θ).smul_mem _ (shift_mem x hZ)), ?_⟩,
    fun i hi => ?_⟩
  · rw [mem_degreeLT]
    exact (Lagrange.degree_interpolate_lt _ hx).trans (by exact_mod_cast hZ)
  · simp only [seedSharing, eval_add, eval_smul, shift_eval_zero hx0, smul_eq_mul, mul_one,
      add_sub_cancel]
  · simp only [seedSharing, eval_add, eval_smul, Lagrange.eval_interpolate_at_node _ hx hi,
      shift_eval_node hi, smul_eq_mul, mul_zero, add_zero]

omit [DecidableEq ι] in
/-- Uniqueness: needs only `θ ≤ |Z| + 1`. Two such sharings agree on the `|Z| + 1` distinct
points `0` and `x i`, `i ∈ Z`, and their difference has degree below `θ`. -/
theorem sharing_unique {θ : ℕ} {x : ι → F} {Z : Finset ι} (hx : Set.InjOn x Z)
    (hx0 : ∀ i ∈ Z, x i ≠ 0) (hZ : θ ≤ Z.card + 1) {v : F} {w : ι → F} {f g : F[X]}
    (hf : IsSeedSharing θ x Z v w f) (hg : IsSeedSharing θ x Z v w g) : f = g := by
  -- `Z.image x` and `insert 0` need decidable equality on `F`; classical, no new hypothesis.
  classical
  have h0 : (0 : F) ∉ Z.image x := by
    simp only [mem_image, not_exists, not_and]
    exact fun i hi h => hx0 i hi h
  refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq (insert 0 (Z.image x)) ?_ ?_
  · rw [card_insert_of_notMem h0, card_image_of_injOn hx]
    have := mem_degreeLT.mp ((degreeLT F θ).sub_mem hf.1.1 hg.1.1)
    exact this.trans_le (by exact_mod_cast hZ)
  · intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · rw [hf.1.2, hg.1.2]
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      rw [hf.2 i hi, hg.2 i hi]

omit [DecidableEq ι] in
/-- With `|Z| = θ − 1`, every mask table determines exactly one sharing of `v` with
`f(x i) = −w i` on `Z`. -/
theorem sharing_existsUnique {θ : ℕ} {x : ι → F} {Z : Finset ι} (hx : Set.InjOn x Z)
    (hx0 : ∀ i ∈ Z, x i ≠ 0) (hZ : Z.card + 1 = θ) (v : F) (w : ι → F) :
    ∃! f, IsSeedSharing θ x Z v w f := by
  classical
  exact ⟨seedSharing x Z v w, sharing_exists hx hx0 (by omega) v w,
    fun _ hg => sharing_unique hx hx0 (by omega) hg (sharing_exists hx hx0 (by omega) v w)⟩

end Unique

section SeedProtocol

variable [DecidableEq ι]

/-- The polynomials of all voters, derived from their masks on `Z`. -/
noncomputable def seedTable (x : ι → F) (Z : Finset ι) (vote : V → F) (w : V → ι → F) :
    V → F[X] :=
  fun j => seedSharing x Z (vote j) (w j)

/-- The masked shares of the wardens in `Z` are `0`, so they are not posted. -/
theorem masked_eq_zero {θ : ℕ} {x : ι → F} {Z : Finset ι} (hx : Set.InjOn x Z)
    (hx0 : ∀ i ∈ Z, x i ≠ 0) (hZ : Z.card < θ) (vote : V → F) (w : V → ι → F) (j : V)
    {i : ι} (hi : i ∈ Z) : masked x (seedTable x Z vote w) w j i = 0 := by
  rw [masked, seedTable, (sharing_exists hx hx0 hZ (vote j) (w j)).2 i hi, neg_add_cancel]

end SeedProtocol

section SeedPrivacy

variable [Fintype V]

/-- `E^Z_T(vote)`: mask tables `w` for which some `f` with `f j (x i) = −w j i` on `Z` has
`(f, w) ∈ E_T(vote)`. In the compressed protocol `w` is the only random choice. -/
def SeedExplains (θ : ℕ) (x : ι → F) (T Z : Finset ι) (wT m : V → ι → F) (o : ι → F)
    (vote : V → F) : Set (V → ι → F) :=
  {w | ∃ f, (f, w) ∈ Explains θ x T wT m o vote ∧ ∀ j, ∀ i ∈ Z, (f j).eval (x i) = -w j i}

/-- The mask shift of Thm. 1 preserves the rule `f j (x i) = −w j i`. -/
theorem shift_mem_seedExplains {θ : ℕ} {x : ι → F} {T Z : Finset ι} (hT : T.card < θ)
    (hx0 : ∀ i ∈ T, x i ≠ 0) {wT m : V → ι → F} {o : ι → F} {vote vote' : V → F}
    (htally : tally vote = tally vote') {w : V → ι → F}
    (hw : w ∈ SeedExplains θ x T Z wT m o vote) :
    (fun j i => w j i - (vote' j - vote j) * (shift x T).eval (x i)) ∈
      SeedExplains θ x T Z wT m o vote' := by
  obtain ⟨f, hfw, hZ⟩ := hw
  refine ⟨fun j => f j + (vote' j - vote j) • shift x T,
    shift_mem_explains hT hx0 htally (p := (f, w)) hfw, fun j i hi => ?_⟩
  simp only [eval_add, eval_smul, hZ j i hi, smul_eq_mul]
  ring

/-- `E^Z_T(vote) ≃ E^Z_T(vote')` whenever the tallies agree. -/
noncomputable def seedViewEquiv {θ : ℕ} {x : ι → F} {T Z : Finset ι} (hT : T.card < θ)
    (hx0 : ∀ i ∈ T, x i ≠ 0) {wT m : V → ι → F} {o : ι → F} {vote vote' : V → F}
    (htally : tally vote = tally vote') :
    SeedExplains θ x T Z wT m o vote ≃ SeedExplains θ x T Z wT m o vote' where
  toFun w := ⟨_, shift_mem_seedExplains hT hx0 htally w.2⟩
  invFun w := ⟨_, shift_mem_seedExplains hT hx0 htally.symm w.2⟩
  left_inv w := by
    ext j i
    simp only
    ring
  right_inv w := by
    ext j i
    simp only
    ring

/-- Privacy of the seed-derived variant: fewer than `θ` wardens at nonzero points find every
vote vector with the same tally explained by the same number of mask tables. `T` and `Z` may
overlap. -/
theorem seed_full_view_privacy {θ : ℕ} {x : ι → F} {T Z : Finset ι} (hT : T.card < θ)
    (hx0 : ∀ i ∈ T, x i ≠ 0) (wT m : V → ι → F) (o : ι → F) {vote vote' : V → F}
    (htally : tally vote = tally vote') :
    Nat.card (SeedExplains θ x T Z wT m o vote) =
      Nat.card (SeedExplains θ x T Z wT m o vote') :=
  Nat.card_congr (seedViewEquiv hT hx0 htally)

end SeedPrivacy

end Votes
