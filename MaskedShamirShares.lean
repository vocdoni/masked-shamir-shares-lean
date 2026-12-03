module

public import MaskedShamirShares.Shamir
public import MaskedShamirShares.Votes

/-!
# Masked Shamir shares: the machine-checked part of the paper

Paper ⟷ Lean:
* Section 2, Shamir sharing: reconstruction `Shamir.correctness`; shares add,
  `Shamir.share_linear`, `Shamir.isSharing_linear`, `Shamir.share_sum`, `Shamir.isSharing_sum`;
  privacy of plain sharing `Shamir.privacyEquiv`.
* Section 3, masked shares: masks cancel `Votes.unmasked_eq_share`; correctness
  `Votes.correctness`; masking hides the shares `Votes.hideEquiv`, `Votes.hide_masked`;
  privacy of masked aggregation `Votes.viewEquiv`, counted by
  `Votes.coalition_full_view_privacy`.
* Not in the paper, seed-derived shares: `Votes.sharing_existsUnique`, `Votes.masked_eq_zero`,
  `Votes.seed_full_view_privacy`.

The axiom listings below must show only `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms Shamir.correctness
#print axioms Shamir.correctness_linear
#print axioms Shamir.isSharing_sum
#print axioms Shamir.privacy
#print axioms Votes.correctness
#print axioms Votes.hide_masked
#print axioms Votes.viewEquiv
#print axioms Votes.coalition_full_view_privacy
#print axioms Votes.sharing_existsUnique
#print axioms Votes.masked_eq_zero
#print axioms Votes.seed_full_view_privacy
