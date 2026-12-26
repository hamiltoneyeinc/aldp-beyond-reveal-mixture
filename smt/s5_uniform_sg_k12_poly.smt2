(set-logic QF_NRA)
(declare-fun k () Real)
(assert (>= k 12))
(define-fun n () Real (- k 1))
(define-fun r () Real (* k (- k 8)))
; Prove (n - 1)/2 - n/(2*r) - n^2/(3*r) > (2/5)*k - 4/5 for all real k >= 12!
; Multiply by 30*r > 0:
;   LHS*30*r = 15*(n-1)*r - 15*n - 10*n*n
;   RHS*30*r = (12*k - 24)*r
(assert (<= (- (- (* 15 (- n 1) r) (* 15 n)) (* 10 n n)) (* (- (* 12 k) 24) r)))
(check-sat)
