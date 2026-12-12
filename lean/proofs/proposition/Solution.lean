import Target
import TomonSliceCover

theorem wishpool_solution : wishpool_target_prop := by
  intro k _ _
  dsimp only
  intro seed j hj₁ hj₂ block tag _ _ x y hx hy
  have hm : 0 < (2 : ℕ) ^ (k / 2) := by positivity
  exact or_congr (TomonProof.sliceCover_iff seed hm hj₁ hj₂ hx hy)
    (TomonProof.sliceCover_iff seed hm hj₁ hj₂ hy hx)
