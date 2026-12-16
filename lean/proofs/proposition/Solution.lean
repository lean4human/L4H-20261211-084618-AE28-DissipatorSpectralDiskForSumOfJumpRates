import Target
import MatrixBridge

open scoped Matrix

theorem wishpool_solution : wishpool_target_prop := by
  intro N m γ L hN hγ htrace hnormal
  dsimp only
  intro hscale lam X hX he
  apply DissipatorDisk.disk_of_canonical_eigenpair L γ hγ
    (fun k => by simpa only [ite_true] using hnormal k k) hscale lam X hX
  simpa only [DissipatorDisk.matrixGenerator_as_sum] using he
