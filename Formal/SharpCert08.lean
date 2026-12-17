module

public import SharpCoverage

@[expose] public section


/-! Part 9 of 14 of the real contact cover.
The kernel checks every one of these 595 closed dyadic cells. -/

namespace Colouring.Sharp.Cover

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem part219 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y (.leaf 0 0 0) (.leaf 0 0 0))
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
    (.x
      (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part220 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y (.leaf 0 0 0) (.leaf 0 0 0))
      (.y
        (.z (.leaf 0 0 0) (.leaf 0 0 0))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.leaf 0 0 0) (.leaf 0 0 0))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part221 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y
          (.z (.leaf 0 0 0) (.leaf 40 4 1))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))
    (.z
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))), ?_⟩
  decide +kernel

theorem part222 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.leaf 0 0 0) (.leaf 40 4 1))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y (.leaf 40 4 1) (.z (.leaf 40 4 1) (.leaf 40 4 1))))
    (.x (.y (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 1))), ?_⟩
  decide +kernel

theorem part223 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 40 4 1)) (.leaf 40 4 1))
        (.z (.x (.leaf 0 0 0) (.leaf 60 3 1)) (.leaf 40 4 1))))
    (.x
      (.y
        (.z (.leaf 40 4 1) (.leaf 40 4 1))
        (.z (.x (.leaf 0 0 0) (.leaf 60 3 1)) (.leaf 60 3 1)))
      (.y (.leaf 40 4 1) (.leaf 60 3 1)))), ?_⟩
  decide +kernel

theorem part224 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part225 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part226 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.leaf 0 0 0) (.leaf 0 0 0))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))
        (.z (.leaf 60 4 1) (.leaf 60 4 1))))), ?_⟩
  decide +kernel

theorem part227 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y (.leaf 0 0 0) (.leaf 0 0 0))
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.leaf 0 0 0) (.leaf 0 0 0))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))))), ?_⟩
  decide +kernel

theorem part228 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y (.leaf 60 4 1) (.leaf 60 4 1)))), ?_⟩
  decide +kernel

theorem part229 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1)))
        (.y (.z (.x (.leaf 0 0 0) (.leaf 60 3 1)) (.leaf 60 3 1)) (.leaf 60 4 1)))
      (.x (.y (.z (.leaf 60 4 1) (.leaf 60 3 1)) (.leaf 60 4 1)) (.leaf 60 4 1)))
    (.z
      (.x (.y (.z (.leaf 60 4 1) (.leaf 60 4 1)) (.leaf 60 4 1)) (.leaf 60 4 2))
      (.x (.leaf 60 4 1) (.leaf 60 4 1)))), ?_⟩
  decide +kernel

theorem part230 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y (.leaf 40 4 1) (.z (.leaf 40 4 1) (.leaf 40 4 1))))
    (.x (.y (.leaf 40 4 1) (.z (.leaf 40 4 1) (.leaf 40 4 1))) (.leaf 40 4 1))), ?_⟩
  decide +kernel

theorem part231 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 40 4 1))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 40 4 1)) (.leaf 40 4 1))
        (.z (.x (.leaf 40 4 1) (.leaf 60 3 1)) (.leaf 60 3 1))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 40 4 1)) (.leaf 40 4 1))
        (.z (.x (.leaf 40 4 1) (.leaf 60 3 1)) (.leaf 40 4 1)))
      (.y (.leaf 60 3 1) (.leaf 60 3 1)))), ?_⟩
  decide +kernel

theorem part232 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z (.x (.leaf 40 4 1) (.leaf 40 4 1)) (.x (.leaf 40 4 1) (.leaf 60 3 1)))
    (.z
      (.x (.y (.leaf 60 3 1) (.leaf 60 3 1)) (.leaf 60 3 1))
      (.x (.leaf 60 3 1) (.leaf 60 3 1)))), ?_⟩
  decide +kernel

theorem part233 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.leaf 40 4 1) (.leaf 40 4 1)) (.x (.leaf 40 4 1) (.leaf 60 3 1)))
      (.z
        (.x (.y (.leaf 40 4 1) (.leaf 60 3 1)) (.leaf 60 3 1))
        (.x (.leaf 60 3 1) (.leaf 60 3 1))))
    (.y (.leaf 40 4 1) (.leaf 60 3 2))), ?_⟩
  decide +kernel

theorem part234 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x
          (.y
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
          (.y (.z (.leaf 60 4 1) (.leaf 60 3 1)) (.leaf 60 4 1)))
        (.x
          (.y (.z (.x (.leaf 0 0 0) (.leaf 60 3 1)) (.leaf 60 3 1)) (.leaf 60 4 1))
          (.leaf 60 4 1)))
      (.z
        (.x
          (.y
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1)))
          (.y (.leaf 60 4 1) (.leaf 60 4 1)))
        (.x (.leaf 60 4 2) (.leaf 60 4 1))))
    (.y
      (.z (.x (.leaf 60 4 1) (.leaf 60 3 1)) (.leaf 60 4 1))
      (.z (.x (.leaf 60 4 1) (.leaf 60 3 1)) (.leaf 60 4 1)))), ?_⟩
  decide +kernel

theorem part235 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.leaf 60 4 1) (.leaf 60 3 1)) (.leaf 60 4 1))
      (.z (.x (.leaf 60 4 1) (.leaf 60 3 1)) (.leaf 60 4 1)))
    (.y (.leaf 60 4 1) (.leaf 60 4 1))), ?_⟩
  decide +kernel

theorem part236 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.leaf 0 0 0) (.leaf 0 0 0)))
    (.y
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x
          (.y (.leaf 0 0 0) (.leaf 0 0 0))
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))))), ?_⟩
  decide +kernel

theorem part237 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
    (.z
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part238 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.z
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part239 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.leaf 0 0 0)
    (.y
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
        (.x
          (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
      (.z
        (.x
          (.leaf 0 0 0)
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
        (.x
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part240 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))
    (.z
      (.x (.leaf 0 0 0) (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part241 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part242 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y (.leaf 0 0 0) (.leaf 0 0 0))
      (.y
        (.z (.leaf 0 0 0) (.leaf 0 0 0))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.leaf 0 0 0) (.leaf 0 0 0))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part243 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part244 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))))), ?_⟩
  decide +kernel

theorem part245 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))))), ?_⟩
  decide +kernel

theorem part246 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))))), ?_⟩
  decide +kernel

theorem part247 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))))), ?_⟩
  decide +kernel

end Colouring.Sharp.Cover
