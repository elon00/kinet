import LeanVerify.Transitions
namespace LeanVerify
def kinetSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= kinetMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
