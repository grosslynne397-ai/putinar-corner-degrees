import Base

/-!
# Degree upper bound by simultaneous Chebyshev doubling

The invariant records three polynomial identities and the quadratic-module
contribution of the auxiliary polynomial W.  All products and degree bounds
are verified before combining them into the final certificate.
-/

noncomputable section

namespace P13
namespace Upper

open MvPolynomial

private abbrev c : ℝ →+* R := MvPolynomial.C
private def t : R := x + y
private def z : R := x * y ^ 2 + y * x ^ 2

private lemma add {n : ℕ} {a b : R} (ha : QM n a) (hb : QM n b) :
    QM n (a + b) := (ha.add hb).mono (by omega)

private lemma degX : x.totalDegree = 1 := totalDegree_X _
private lemma degY : y.totalDegree = 1 := totalDegree_X _
private lemma degT : t.totalDegree ≤ 1 := by
  unfold t
  apply (totalDegree_add _ _).trans
  rw [degX, degY]
  decide

private lemma degTwo : (2 : R).totalDegree = 0 := by
  have h : c 2 = 2 := by rw [map_ofNat]
  rw [← h]
  exact totalDegree_C _

private lemma half : 2 * c (1 / 2) = 1 := by
  have h : (2:ℝ) * (1 / 2) = 1 := by norm_num
  simpa only [map_mul, map_ofNat, map_one] using congrArg c h

private lemma qzero : QM 0 0 := by
  simpa only [map_zero, zero_mul] using QM.scale 0 le_rfl QM.one

private lemma qt : QM 1 t := add QM.x QM.y

private lemma qz : QM 3 z := by
  exact add ((QM.x.mulSq y).mono (by rw [degY]))
    ((QM.y.mulSq x).mono (by rw [degX]))

private lemma qcube : QM 3 (x ^ 3 + y ^ 3) := by
  rw [show x ^ 3 = x * x ^ 2 by ring, show y ^ 3 = y * y ^ 2 by ring]
  exact add ((QM.x.mulSq x).mono (by rw [degX]))
    ((QM.y.mulSq y).mono (by rw [degY]))

private lemma qdiff : QM 2 (2 - t) := by
  have h {p : R} (hp : p.totalDegree = 1) : QM 2 ((1 - p) ^ 2) := by
    have hd := totalDegree_sub (1 : R) p
    rw [totalDegree_one, hp] at hd
    have hq : QM 2 (1 * (1 - p) ^ 2) := (QM.one.mulSq (1 - p)).mono (by omega)
    simpa only [one_mul] using hq
  have hh := add (add (add (h degX) (h degY)) QM.ball) (QM.one.mono (by decide))
  have he : 2 - t = c (1 / 2) * ((1 - x)^2 + (1 - y)^2 + ball + 1) := by
    calc
      _ = 2 * c (1 / 2) * (2 - t) := by rw [half, one_mul]
      _ = _ := by unfold ball t; ring
  rw [he]
  exact QM.scale _ (by norm_num) hh

private structure Inv (n : ℕ) (d : ℝ) (T P W U : R) : Prop where
  dt : T.totalDegree ≤ n
  dp : P.totalDegree + 1 ≤ n
  du : U.totalDegree + 1 ≤ n
  qw : QM (2*n + 1) (W * z)
  eqT : 1 - T = c d ^ 2 * t * P
  eqP : 1 - P = t * W
  eqU : 1 - T ^ 2 = t * (2 - t) * U ^ 2

private lemma initial : Inv 1 1 (1 - t) 1 0 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (totalDegree_sub _ _).trans
    rw [totalDegree_one]
    exact max_le (by decide) degT
  · rw [totalDegree_one]
  · rw [totalDegree_one]
  · rw [zero_mul]
    exact qzero.mono (by decide)
  · rw [map_one]
    ring
  · ring
  · ring

private lemma double {n : ℕ} {d : ℝ} {T P W U : R} (H : Inv n d T P W U) :
    Inv (2*n) (2*d) (2*T^2 - 1) (c (1/2)*P*(1+T))
      (W + c (d^2/2)*P^2) (2*T*U) := by
  have dt := H.dt
  have dp := H.dp
  have du := H.du
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := totalDegree_pow T 2
    have h2 := totalDegree_mul 2 (T^2)
    have h3 := totalDegree_sub (2*T^2) 1
    rw [degTwo] at h2
    rw [totalDegree_one] at h3
    omega
  · have h1 := totalDegree_mul (c (1/2)) P
    have h2 := totalDegree_add 1 T
    have h3 := totalDegree_mul (c (1/2)*P) (1+T)
    rw [show (c (1/2)).totalDegree = 0 from totalDegree_C _] at h1
    rw [totalDegree_one] at h2
    omega
  · have h1 := totalDegree_mul 2 T
    have h2 := totalDegree_mul (2*T) U
    rw [degTwo] at h1
    omega
  · rw [add_mul, show c (d^2/2)*P^2 * z = c (d^2/2) * (z * P^2) by ring]
    exact add (H.qw.mono (by omega))
      (QM.scale _ (by positivity) ((qz.mulSq P).mono (by omega)))
  · rw [map_mul, map_ofNat]
    calc
      _ = 2 * (1 + T) * (1 - T) := by ring
      _ = 2 * c (1/2) * (2 * (1 + T) * (1 - T)) := by rw [half, one_mul]
      _ = _ := by rw [H.eqT]; ring
  · have hc : c (d^2/2) = c (1/2) * c d ^ 2 := by
      rw [show d^2/2 = (1/2)*d^2 by ring, map_mul, map_pow]
    calc
      _ = 1 - P + c (1/2)*P*(1-T) + (1 - 2*c (1/2))*P := by ring
      _ = _ := by rw [H.eqP, H.eqT, half, hc]; ring
  · calc
      _ = 4*T^2 * (1 - T^2) := by ring
      _ = _ := by rw [H.eqU]; ring

private lemma iter (k : ℕ) :
    ∃ T P W U : R, Inv (2^k) ((2:ℝ)^k) T P W U := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ⟨_, _, _, _, initial⟩
  | succ k ih =>
    obtain ⟨T, P, W, U, H⟩ := ih
    rw [pow_succ', pow_succ']
    exact ⟨_, _, _, _, double H⟩

private lemma signedSquare {n : ℕ} {d : ℝ} {T P W U : R} (H : Inv n d T P W U)
    (a : ℝ) {p q : R} (hp : QM 1 p) (hq : q.totalDegree = 1) :
    QM (2*n + 1) (p * (c d * P * q + c a * T)^2) := by
  apply (hp.mulSq _).mono
  have ht := H.dt
  have hP := H.dp
  have h1 := totalDegree_mul (c d) P
  have h2 := totalDegree_mul (c d*P) q
  have h3 := totalDegree_mul (c a) T
  have h4 := totalDegree_add (c d * P * q) (c a * T)
  rw [show (c d).totalDegree = 0 from totalDegree_C _] at h1
  rw [show (c a).totalDegree = 0 from totalDegree_C _] at h3
  omega

private lemma squareIdentity {n : ℕ} {d : ℝ} {T P W U : R} (H : Inv n d T P W U)
    (a : ℝ) (ha : 4 * d * a = 1) :
    QM (2*n + 1) (x*y + (c a*T)^2 * t) := by
  have ha' : 4 * c d * c a = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using congrArg c ha
  have coeff : t * ((c d*P)^2 + W) + 4*(c d*P)*(c a*T) = 1 := by
    calc
      _ = P * (c d^2*t*P) + t*W + (4*c d*c a)*P*T := by ring
      _ = 1 := by rw [← H.eqT, ← H.eqP, ha']; ring
  have split : x*y + (c a*T)^2 * t =
      x*(c d*P*y + c a*T)^2 + y*(c d*P*x + c a*T)^2 + W*z := by
    calc
      _ = x*y * (t * ((c d*P)^2 + W) + 4*(c d*P)*(c a*T)) + (c a*T)^2*t := by
        rw [coeff, mul_one]
      _ = _ := by unfold z t; ring
  rw [split]
  exact add (add (signedSquare H a QM.x degY) (signedSquare H a QM.y degX)) H.qw

private lemma finish {n : ℕ} {d : ℝ} {T P W U : R} (H : Inv n d T P W U)
    (a e : ℝ) (ha : 4*d*a = 1) (he : 0 ≤ e - a^2) :
    QM (2*n + 2) (obj e) := by
  have du := H.du
  have h1 := (squareIdentity H a ha).mono (show 2*n+1 ≤ 2*n+2 by omega)
  have h2 : QM (2*n + 2) (c (e-a^2)*t) := QM.scale _ he (qt.mono (by omega))
  have h3 : QM (2*n + 2) (c (a^2) * ((2-t) * (t * U)^2)) := by
    have hd := totalDegree_mul t U
    have ht := degT
    exact QM.scale _ (sq_nonneg a) ((qdiff.mulSq _).mono (by omega))
  have h4 : QM (2*n + 2) (x^3 + y^3) := qcube.mono (by omega)
  have id : x*y + (c a*T)^2*t + c (e-a^2)*t + c (a^2) * ((2-t) * (t * U)^2)
      + (x^3 + y^3) = obj e := by
    calc
      _ = x*y+x^3+y^3+c e*t + t*c a^2 * (t*(2-t)*U^2 - (1-T^2)) := by
        rw [map_sub, map_pow]
        ring
      _ = _ := by rw [← H.eqU, sub_self, mul_zero, add_zero]; rfl
  rw [← id]
  exact add (add (add h1 h2) h3) h4

end Upper

open Upper in
theorem upper (k : ℕ) (e : ℝ) (he : 1 ≤ 16 * (2:ℝ)^(2*k) * e) :
    QM (2 * 2^k + 2) (obj e) := by
  obtain ⟨T, P, W, U, H⟩ := iter k
  let d := (2:ℝ)^k
  let a := (4*d)⁻¹
  have hd : 0 < d := by unfold d; positivity
  have ha : 4*d*a = 1 := mul_inv_cancel₀ (by positivity)
  have hs : 16*d^2*a^2 = 1 := by
    rw [show 16*d^2*a^2 = (4*d*a)^2 by ring, ha, one_pow]
  have hu : 1 ≤ 16 * d^2 * e := by
    unfold d
    rw [← pow_mul, Nat.mul_comm k]
    exact he
  apply finish H a e ha
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 16 * d^2 by positivity)
  rw [mul_zero, mul_sub, hs]
  exact sub_nonneg.mpr hu

#print axioms upper

end P13

