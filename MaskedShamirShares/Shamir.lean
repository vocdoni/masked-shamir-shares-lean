module

public import Mathlib.LinearAlgebra.Lagrange

/-!
# Shamir secret sharing (Section 2 of the paper)

`(θ, ν)` Shamir sharing over a field `F`, indexed by an arbitrary party type `ι` with evaluation
points `x : ι → F`.

* `IsSharing θ s f`: `f` is a sharing of `s`, i.e. `deg f < θ` and `f(0) = s`.
* `share x f i = f(xᵢ)`: the share of party `i`; `share x f` is the share vector `Sh(f)`.
* `reconstruct S x y`: `Rec_S(y)`, Lagrange interpolation through the points of `S` evaluated
  at `0`.

`correctness` is Lagrange reconstruction; `share_linear`, `isSharing_linear`, `isSharing_sum`
and `correctness_linear` are the linearity of sharing, i.e. Benaloh's observation that Shamir
shares add. `privacy` is the classical secrecy of Shamir sharing, stated as a bijection between
the dealer polynomials consistent with any two secrets.
-/

@[expose] public section

open Polynomial Finset

namespace Shamir

variable {F : Type*} [Field F] {ι : Type*}

/-- `f` is a sharing of `s` at threshold `θ`: `deg f < θ` and `f(0) = s`. -/
def IsSharing (θ : ℕ) (s : F) (f : F[X]) : Prop :=
  f ∈ degreeLT F θ ∧ f.eval 0 = s

/-- Share of party `i`; `share x f : ι → F` is the share vector `Sh(f) = (f(xᵢ))ᵢ`. -/
def share (x : ι → F) (f : F[X]) (i : ι) : F := f.eval (x i)

/-! ## Linearity -/

section Linear

theorem share_add (x : ι → F) (f g : F[X]) : share x (f + g) = share x f + share x g := by
  funext i
  simp only [share, eval_add, Pi.add_apply]

theorem share_smul (x : ι → F) (c : F) (f : F[X]) : share x (c • f) = c • share x f := by
  funext i
  simp only [share, eval_smul, smul_eq_mul, Pi.smul_apply]

/-- `Sh(u·f + v·g) = u·Sh(f) + v·Sh(g)`. -/
theorem share_linear (x : ι → F) (u v : F) (f g : F[X]) :
    share x (u • f + v • g) = u • share x f + v • share x g := by
  rw [share_add, share_smul, share_smul]

theorem isSharing_add {θ : ℕ} {a b : F} {f g : F[X]}
    (hf : IsSharing θ a f) (hg : IsSharing θ b g) : IsSharing θ (a + b) (f + g) :=
  ⟨(degreeLT F θ).add_mem hf.1 hg.1, by simp only [eval_add, hf.2, hg.2]⟩

theorem isSharing_smul {θ : ℕ} {a : F} {f : F[X]} (c : F) (hf : IsSharing θ a f) :
    IsSharing θ (c * a) (c • f) :=
  ⟨(degreeLT F θ).smul_mem c hf.1, by simp only [eval_smul, hf.2, smul_eq_mul]⟩

/-- If `f, g` are sharings of `a, b` then `u·f + v·g` is a sharing of `u·a + v·b`. -/
theorem isSharing_linear {θ : ℕ} {a b : F} {f g : F[X]} (u v : F)
    (hf : IsSharing θ a f) (hg : IsSharing θ b g) :
    IsSharing θ (u * a + v * b) (u • f + v • g) :=
  isSharing_add (isSharing_smul u hf) (isSharing_smul v hg)

/-- `Sh(∑ⱼ fⱼ) = ∑ⱼ Sh(fⱼ)`: parties add their shares locally. -/
theorem share_sum {κ : Type*} (x : ι → F) (J : Finset κ) (f : κ → F[X]) :
    share x (∑ j ∈ J, f j) = ∑ j ∈ J, share x (f j) := by
  funext i
  simp only [share, Finset.sum_apply, eval_finsetSum]

/-- Sharings of `aⱼ` sum to a sharing of `∑ⱼ aⱼ` (Benaloh's additive homomorphism). -/
theorem isSharing_sum {κ : Type*} {θ : ℕ} (J : Finset κ) {a : κ → F} {f : κ → F[X]}
    (hf : ∀ j ∈ J, IsSharing θ (a j) (f j)) :
    IsSharing θ (∑ j ∈ J, a j) (∑ j ∈ J, f j) :=
  ⟨(degreeLT F θ).sum_mem fun j hj => (hf j hj).1,
    by rw [eval_finsetSum]; exact Finset.sum_congr rfl fun j hj => (hf j hj).2⟩

end Linear

/-! ## Reconstruction -/

section Correctness

variable [DecidableEq ι]

/-- `Rec_S(y)`: the Lagrange interpolant through `{(xᵢ, yᵢ) : i ∈ S}`, evaluated at `0`. -/
noncomputable def reconstruct (S : Finset ι) (x : ι → F) (y : ι → F) : F :=
  (Lagrange.interpolate S x y).eval 0

/-- Interpolating `≥ θ` shares at distinct points recovers the whole polynomial. -/
theorem interpolate_shares {θ : ℕ} {f : F[X]} {S : Finset ι} {x : ι → F}
    (hx : Set.InjOn x S) (hf : f ∈ degreeLT F θ) (hS : θ ≤ S.card) :
    Lagrange.interpolate S x (share x f) = f := by
  rw [mem_degreeLT] at hf
  exact (Lagrange.eq_interpolate hx (hf.trans_le (by exact_mod_cast hS))).symm

/-- Any `≥ θ` parties with distinct points reconstruct the secret. -/
theorem correctness {θ : ℕ} {s : F} {f : F[X]} {S : Finset ι} {x : ι → F}
    (hf : IsSharing θ s f) (hx : Set.InjOn x S) (hS : θ ≤ S.card) :
    reconstruct S x (share x f) = s := by
  rw [reconstruct, interpolate_shares hx hf.1 hS, hf.2]

/-- `Rec_S` is linear on share vectors, so parties computing `u·yᵢ + v·zᵢ` locally let any `θ` of
them reconstruct `u·a + v·b`. -/
theorem correctness_linear {θ : ℕ} {a b : F} {f g : F[X]} {S : Finset ι} {x : ι → F} (u v : F)
    (hf : IsSharing θ a f) (hg : IsSharing θ b g) (hx : Set.InjOn x S) (hS : θ ≤ S.card) :
    reconstruct S x (u • share x f + v • share x g) = u * a + v * b := by
  rw [← share_linear]
  exact correctness (isSharing_linear u v hf hg) hx hS

end Correctness

/-! ## Privacy of plain Shamir sharing -/

/-- Sharings of `s` that agree with the observed shares `y` on `T`. -/
def Consistent (θ : ℕ) (x : ι → F) (T : Finset ι) (y : ι → F) (s : F) : Set F[X] :=
  {f | IsSharing θ s f ∧ ∀ i ∈ T, f.eval (x i) = y i}

/-- `Δ_T(X) = ∏_{i∈T} (X − xᵢ)/(−xᵢ)`: vanishes on `T`, equals `1` at `0`. Adding multiples of it
moves the secret without changing any share in `T`. -/
noncomputable def shift (x : ι → F) (T : Finset ι) : F[X] :=
  (∏ i ∈ T, (-x i))⁻¹ • Lagrange.nodal T x

theorem shift_eval_zero {x : ι → F} {T : Finset ι} (hx0 : ∀ i ∈ T, x i ≠ 0) :
    (shift x T).eval 0 = 1 := by
  have h : ∏ i ∈ T, (-x i) ≠ 0 := prod_ne_zero_iff.mpr fun i hi => neg_ne_zero.mpr (hx0 i hi)
  simp only [shift, eval_smul, Lagrange.eval_nodal, zero_sub, smul_eq_mul, inv_mul_cancel₀ h]

theorem shift_eval_node {x : ι → F} {T : Finset ι} {i : ι} (hi : i ∈ T) :
    (shift x T).eval (x i) = 0 := by
  simp only [shift, eval_smul, Lagrange.eval_nodal_at_node hi, smul_eq_mul, mul_zero]

theorem shift_mem {θ : ℕ} (x : ι → F) {T : Finset ι} (hT : T.card < θ) :
    shift x T ∈ degreeLT F θ := by
  rw [mem_degreeLT]
  calc (shift x T).degree ≤ (Lagrange.nodal T x).degree := degree_smul_le _ _
    _ = T.card := Lagrange.degree_nodal
    _ < θ := by exact_mod_cast hT

/-- `f ↦ f + (s' − s)·Δ_T` is a bijection between the sharings of `s` and of `s'` consistent with
the view of fewer than `θ` parties. -/
noncomputable def privacyEquiv {θ : ℕ} {x : ι → F} {T : Finset ι} {y : ι → F}
    (hT : T.card < θ) (hx0 : ∀ i ∈ T, x i ≠ 0) (s s' : F) :
    Consistent θ x T y s ≃ Consistent θ x T y s' where
  toFun f := ⟨f.1 + (s' - s) • shift x T,
    ⟨(degreeLT F θ).add_mem f.2.1.1 ((degreeLT F θ).smul_mem _ (shift_mem x hT)),
      by simp only [eval_add, f.2.1.2, eval_smul, shift_eval_zero hx0, smul_eq_mul, mul_one,
        add_sub_cancel]⟩,
    fun i hi => by simp only [eval_add, f.2.2 i hi, eval_smul, shift_eval_node hi, smul_eq_mul,
      mul_zero, add_zero]⟩
  invFun g := ⟨g.1 - (s' - s) • shift x T,
    ⟨(degreeLT F θ).sub_mem g.2.1.1 ((degreeLT F θ).smul_mem _ (shift_mem x hT)),
      by simp only [eval_sub, g.2.1.2, eval_smul, shift_eval_zero hx0, smul_eq_mul, mul_one,
        sub_sub_cancel]⟩,
    fun i hi => by simp only [eval_sub, g.2.2 i hi, eval_smul, shift_eval_node hi, smul_eq_mul,
      mul_zero, sub_zero]⟩
  left_inv f := by ext1; simp only [add_sub_cancel_right]
  right_inv g := by ext1; simp only [sub_add_cancel]

/-- Fewer than `θ` shares at nonzero points explain every secret equally well. -/
theorem privacy {θ : ℕ} {x : ι → F} {T : Finset ι} {y : ι → F}
    (hT : T.card < θ) (hx0 : ∀ i ∈ T, x i ≠ 0) (s s' : F) :
    Nat.card (Consistent θ x T y s) = Nat.card (Consistent θ x T y s') :=
  Nat.card_congr (privacyEquiv hT hx0 s s')

end Shamir
