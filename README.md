# Masked Shamir shares: machine-checked core

Lean 4 + Mathlib formalisation of Sections 2 and 3 of the paper
*Threshold Tallying from Masked Shamir Shares*.

| Paper | Lean |
|---|---|
| Section 2, Def. 1 sharing and share vector | `Shamir.IsSharing`, `Shamir.share` |
| Lemma 1, reconstruction | `Shamir.correctness` |
| Prop. 1, additive homomorphism | `Shamir.isSharing_linear`, `Shamir.share_linear` |
| Cor. 1, shares add locally | `Shamir.share_sum`, `Shamir.isSharing_sum`; reconstruction of the sum composes them with `Shamir.correctness` |
| Lemma 2, privacy of Shamir sharing | `Shamir.shift` (`Δ_T`), `Shamir.privacyEquiv`, `Shamir.privacy` |
| Section 3, Defs. 2–3 masked share, aggregation | `Votes.masked`, `Votes.received`, `Votes.unmasked` |
| Lemma 3, masks cancel | `Votes.unmasked_eq_share` |
| Prop. 2, correctness of masked aggregation | `Votes.correctness` |
| Prop. 3, masking hides the shares | `Votes.hideEquiv`, `Votes.hide_masked` |
| Thm. 1, privacy of masked aggregation | `Votes.viewEquiv`; counting form `Votes.coalition_full_view_privacy` |
| not in the paper: seed-derived shares | `Votes.sharing_existsUnique`, `Votes.masked_eq_zero`, `Votes.seed_full_view_privacy` |

Files: `MaskedShamirShares/Shamir.lean`, `MaskedShamirShares/Votes.lean`;
`MaskedShamirShares.lean` imports both and prints the axioms of the main theorems (only
`propext`, `Classical.choice`, `Quot.sound`).

Not modelled, as stated in the paper: probability (Cors. 2 and 3; privacy is a bijection between
explanations), the KEM, hash commitments, zero-knowledge proofs, complaints, dishonest sharings
(the `IsSharing` hypothesis is what the ballot proof enforces), and the instance over `𝔽_q`.

Build (needs [elan](https://github.com/leanprover/elan)):

```sh
lake exe cache get   # prebuilt Mathlib
lake build
```
