import LeanVerify.Correctness
namespace LeanVerify
def kinetInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (kinetMint kinetInit 2 (2 * kinetUnitCostWei)).isSome = true := by decide
example : kinetMint { kinetInit with locked := 2 } 1 kinetUnitCostWei = none := by decide
example : kinetAcceptOwner kinetInit 0 = none := by decide
end LeanVerify
