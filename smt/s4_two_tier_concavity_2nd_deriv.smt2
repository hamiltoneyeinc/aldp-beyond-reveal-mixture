(set-logic QF_NRA)
(declare-fun a () Real) (declare-fun b () Real) (declare-fun R () Real) (declare-fun logR () Real)
(assert (>= a 1)) (assert (>= b 0)) (assert (>= R 1)) (assert (>= logR 0))
(define-fun T () Real (+ (* a R) b))
; h''(b) = -(T + 2*a*R*logR) / T^3; verify numerator T + 2*a*R*logR > 0 strictly!
(assert (<= (+ T (* 2 a R logR)) 0))
(check-sat)
