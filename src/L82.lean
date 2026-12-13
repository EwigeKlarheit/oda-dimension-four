import L81

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

variable {e f : ℤ}

variable {u:V}

namespace Peak
variable (P:S.Peak v w u i j h k l n b)
include P

theorem open_floor {p:R4} (R:S.Outside z i) (ht:S.Tall i) (H:S.InnerRim i j p)
    (Q₁:S.Pos i j h k 1 1 0 0) (Q₂:S.Pos i j l k 1 1 0 0) (Q₃:S.Pos i j l h 1 1 0 0) :
    S.Receive i j p:=by
  obtain ⟨hh,hk,hl,hp⟩:=P.pieces H
  let a:=min n (S.floors p h)
  let e:=min (n-a) (S.floors p k)
  have hb:=P.size R ht
  have hn:=P.width
  have hf (g) (hm:1≤S.pack p g) : 0≤S.floors p g :=floors_nonneg (by linarith)
  have ha:0≤a:=le_min (by omega) (hf _ hh)
  have ha':a≤n:=min_le_left _ _
  have he:0≤e:=le_min (by omega) (hf _ hk)
  have he':e≤n-a:=min_le_left _ _
  have hu:(a:ℝ)≤S.pack p h:=Int.le_floor.mp (min_le_right _ _)
  have hv:(e:ℝ)≤S.pack p k:=Int.le_floor.mp (min_le_right _ _)
  have hw:((n-a-e:ℤ):ℝ)≤S.pack p l:=by
    apply Int.le_floor.mp
    have hv₀: n≤S.floors p h+S.floors p k+S.floors p l:=by
      have hv₁:(n:ℝ)<((S.floors p h+S.floors p k+S.floors p l+1:ℤ):ℝ):=by
        push_cast
        unfold floors
        linarith only [hp,Int.lt_floor_add_one (S.pack p h),Int.lt_floor_add_one (S.pack p k),
          Int.lt_floor_add_one (S.pack p l),show (1:ℝ)≤b by exact_mod_cast hb]
      have hv₂:n<S.floors p h+S.floors p k+S.floors p l+1:=by exact_mod_cast hv₁
      omega
    have :=hf _ hl;have :=hf _ hk
    unfold e a floors at *
    omega
  obtain ⟨x,hx,xi,xj,xh,xk⟩:=P.floor_site ha he (by omega)
  refine ⟨x,⟨hx,xi,xj⟩,P.base.real_strip (t:=1) (s:=1) (a:=0) (b:=1+b) (m:=1+b) (n:= -1)
    ?_ ?_ ?_ ?_ ?_ ?_ Q₁ ?_ (P.gate Q₂) ?_⟩
  · rw [val_reflect,H.sum,xi];norm_num
  · rw [val_reflect,H.tight,xj];norm_num
  · rw [val_reflect,xh,Int.cast_zero];exact sub_nonneg.mpr hu
  · rw [val_reflect,xh];push_cast at hw ⊢;linarith only [hp,hw,hv]
  · rw [val_reflect,xk];exact sub_nonneg.mpr hv
  · rw [val_reflect,val_reflect,xh,xk];push_cast at hw ⊢;linarith only [hp,hw]
  · simpa using (P.swap.gate Q₃).swap
  simpa using P.gate Q₂

end Peak

end Oda.Concrete.Smooth

