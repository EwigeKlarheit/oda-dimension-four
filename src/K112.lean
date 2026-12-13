import K111

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Pier
variable (P:S.Pier z v w i j h k g l r n a b c d')
include P

theorem close : S.SumHit j i h k := by
  rcases P.mixed_case with Q|⟨ha,hb,W,e,U,he⟩
  · by_cases hr:S.climb h (fun u=>u=k)
    · exact ⟨1,1,2,0,Q.switch,(P.second hr).switch,by omega,by omega,by omega⟩
    obtain ⟨W,e,H⟩ := P.stop hr
    obtain ⟨t,ht,ht',ht'',hv⟩ := P.enough H
    have he := H.positive P.near.high
    rcases P.rising H ht (by omega) hv with R|⟨_,hb,ha,u,m,U⟩
    · exact ⟨t+1,1,t,2,(P.positive_one H (by omega) (by omega)).switch,R.switch,
        by omega,by omega,by omega⟩
    by_cases he':e=1
    · subst e
      exact ⟨3,2,2,3,(P.third H U ha hb).switch,(P.fourth H U ha hb).switch,
        by omega,by omega,by omega⟩
    have hp := P.positive_one H (t:=3) (by omega) (by omega)
    rcases P.rising H (t:=2) (by omega) (by omega) (by omega) with R|⟨h,_⟩
    · exact ⟨3,1,2,2,hp.switch,R.switch,by omega,by omega,by omega⟩
    omega
  exact P.simplex ha hb U he

end Pier

end Oda.Concrete.Smooth

