import Target
import GTarget
import GNoSolo

-- Büyükçolak and Kuenzel, arXiv 2612.08962v1, Conjecture 5.6.
-- The private-neighbor approach and efficient domination exchange
-- build on Proposition 3.4 and Lemmas 3.5 and 3.8 of that paper.
-- GNoSolo handles seven-cycle rotations, GBlock the efficient case.
theorem wishpool_solution : wishpool_target_prop := by
  apply G7.close_target
  intro V _ G H
  exact G7.no_solo H
