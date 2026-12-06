import LeanVerify.Invariants
namespace LeanVerify
theorem sheldon_glashow_ai_curve_price_nonzero (supply : Nat) :
    sheldon_glashow_aiCurvePrice supply > 0 := by
  unfold sheldon_glashow_aiCurvePrice sheldon_glashow_aiInitialPrice
  omega

theorem sheldon_glashow_ai_unauthorized_disburse_rejected (st : ReserveState) (caller amt : Nat)
    (hAuth : caller != st.authority) : sheldon_glashow_aiDisburse st caller amt = none := by
  simp [sheldon_glashow_aiDisburse, hAuth]

theorem sheldon_glashow_ai_over_reserve_disburse_rejected (st : ReserveState) (caller amt : Nat)
    (hOver : amt > st.reserveLamports) : sheldon_glashow_aiDisburse st caller amt = none := by
  unfold sheldon_glashow_aiDisburse
  have hCmp : decide (amt > st.reserveLamports) = true := decide_eq_true hOver
  rw [hCmp]
  simp
end LeanVerify
