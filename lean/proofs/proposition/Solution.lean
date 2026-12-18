import Target
import Selection
import Allocate
import Paths

open TriRamsey

theorem wishpool_solution : wishpool_target_prop := by
  intro m internal src dst pos increasing _all cutoff o t
  have size : cutoff = 4 * (count01 internal src dst + count12 internal src dst +
      count02 internal src dst + 3) := by
    rw [counts_sum internal src dst increasing, Nat.add_comm _ 3]
  obtain ⟨x,y,z,xy,yz,xz,A,B,C,sA,sB,sC,ca,cb,cc,ab,ac,bc,avoid⟩ :=
    select_three t _ _ _ size
  obtain ⟨p,q,hp,hq,apart,legs⟩ :=
    allocate internal src dst increasing xy yz xz sA sB sC ca.ge cb.ge cc.ge ab ac bc avoid
  exact route t pos p hp q hq (fun i j => (apart j i).symm) legs
