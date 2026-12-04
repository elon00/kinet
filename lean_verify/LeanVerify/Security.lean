import LeanVerify.Invariants
namespace LeanVerify
theorem kinet_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : kinetMint st amt val = none := by
  simp [kinetMint, hLock]

theorem kinet_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * kinetUnitCostWei) : kinetMint st amt val = none := by
  unfold kinetMint
  simp [Nat.not_le_of_lt hUnder]

theorem kinet_zero_owner_rejected (st : ContractState) :
    kinetAcceptOwner st 0 = none := by
  simp [kinetAcceptOwner]
end LeanVerify
