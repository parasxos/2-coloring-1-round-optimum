module

public import SharpCoverage

@[expose] public section


/-! Part 3 of 14 of the real contact cover.
The kernel checks every one of these 597 closed dyadic cells. -/

namespace Colouring.Sharp.Cover

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem part041 :
    Covered (BoxLo (BoxHi (BoxHi startW))) (BoxLo (BoxLo (BoxHi startD))) (BoxHi (BoxHi (BoxHi (BoxLo startd)))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x
          (.leaf 0 0 0)
          (.y (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))) (.leaf 0 0 0)))
        (.x
          (.leaf 0 0 0)
          (.y
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))))
      (.z
        (.leaf 0 0 0)
        (.x
          (.leaf 0 0 0)
          (.y
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
            (.z (.leaf 0 0 0) (.leaf 0 0 0))))))
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part042 :
    Covered (BoxLo (BoxHi (BoxHi startW))) (BoxHi (BoxLo (BoxHi startD))) (BoxHi (BoxHi (BoxLo startd))) := by
  refine ⟨(.z
    (.x
      (.leaf 0 0 0)
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
        (.leaf 0 0 0))
      (.y
        (.z
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
          (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part043 :
    Covered (BoxHi (BoxHi (BoxHi startW))) (BoxLo (BoxHi startD)) (BoxHi (BoxHi (BoxLo startd))) := by
  refine ⟨(.y
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.leaf 0 0 0)))
    (.z
      (.x
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
        (.leaf 0 0 0))
      (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part044 :
    Covered (BoxHi (BoxHi startW)) (BoxHi (BoxHi startD)) (BoxHi (BoxLo startd)) := by
  refine ⟨(.z
    (.x
      (.leaf 0 0 0)
      (.y
        (.z
          (.x (.leaf 0 0 0) (.leaf 0 0 0))
          (.x
            (.y (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))) (.leaf 0 0 0))
            (.leaf 0 0 0)))
        (.leaf 0 0 0)))
    (.x
      (.y
        (.z
          (.leaf 0 0 0)
          (.x
            (.leaf 0 0 0)
            (.y
              (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
              (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
        (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z
          (.x
            (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))
            (.leaf 0 0 0))
          (.leaf 0 0 0))
        (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part045 :
    Covered (BoxLo startW) (BoxLo startD) (BoxLo (BoxHi startd)) := by
  refine ⟨(.leaf 0 0 0), ?_⟩
  decide +kernel

theorem part046 :
    Covered (BoxLo (BoxLo startW)) (BoxLo startD) (BoxHi (BoxHi startd)) := by
  refine ⟨(.leaf 0 0 0), ?_⟩
  decide +kernel

theorem part047 :
    Covered (BoxHi (BoxLo startW)) (BoxLo (BoxLo startD)) (BoxLo (BoxHi (BoxHi startd))) := by
  refine ⟨(.x
    (.leaf 0 0 0)
    (.y
      (.z
        (.x
          (.leaf 0 0 0)
          (.y
            (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
            (.z
              (.leaf 0 0 0)
              (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))))
        (.x
          (.leaf 0 0 0)
          (.y
            (.z
              (.x (.leaf 0 0 0) (.y (.leaf 20 3 1) (.leaf 30 3 1)))
              (.x (.leaf 20 4 1) (.leaf 30 3 2)))
            (.z (.x (.leaf 0 0 0) (.leaf 30 5 1)) (.leaf 40 4 2)))))
      (.z
        (.x (.leaf 0 0 0) (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
        (.x
          (.leaf 0 0 0)
          (.y
            (.z (.x (.leaf 0 0 0) (.leaf 40 4 2)) (.leaf 60 4 1))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))))), ?_⟩
  decide +kernel

theorem part048 :
    Covered (BoxHi (BoxLo startW)) (BoxLo (BoxLo startD)) (BoxHi (BoxHi (BoxHi startd))) := by
  refine ⟨(.x
    (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
    (.y
      (.z
        (.x (.y (.leaf 30 3 1) (.leaf 60 3 1)) (.y (.leaf 30 3 2) (.leaf 60 3 1)))
        (.leaf 40 4 2))
      (.z (.x (.leaf 40 5 1) (.y (.leaf 0 0 0) (.leaf 0 0 0))) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part049 :
    Covered (BoxHi (BoxLo startW)) (BoxHi (BoxLo startD)) (BoxHi (BoxHi startd)) := by
  refine ⟨(.z
    (.x
      (.leaf 0 0 0)
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part050 :
    Covered (BoxLo startW) (BoxHi startD) (BoxHi startd) := by
  refine ⟨(.z
    (.leaf 0 0 0)
    (.x
      (.leaf 0 0 0)
      (.y
        (.z
          (.x (.leaf 0 0 0) (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
        (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part051 :
    Covered (BoxLo (BoxLo (BoxHi startW))) (BoxLo (BoxLo startD)) (BoxLo (BoxLo (BoxHi startd))) := by
  refine ⟨(.leaf 0 0 0), ?_⟩
  decide +kernel

theorem part052 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi startW)))) (BoxLo (BoxLo (BoxLo startD))) (BoxLo (BoxLo (BoxLo (BoxHi startd)))) := by
  refine ⟨(.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part053 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi startW)))) (BoxLo (BoxLo (BoxLo (BoxLo startD)))) (BoxLo (BoxLo (BoxLo (BoxHi startd)))) := by
  refine ⟨(.z
    (.x
      (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.leaf 0 0 0) (.leaf 0 0 0))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z
          (.x (.leaf 0 0 0) (.leaf 0 0 0))
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))))), ?_⟩
  decide +kernel

theorem part054 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi startW)))) (BoxHi (BoxLo (BoxLo (BoxLo startD)))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.x
    (.y
      (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part055 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi startW)))) (BoxHi (BoxLo (BoxLo (BoxLo startD)))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.y
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x
          (.y (.leaf 0 0 0) (.leaf 0 0 0))
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x
          (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
          (.y
            (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
            (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))))), ?_⟩
  decide +kernel

theorem part056 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi startW)))) (BoxLo (BoxLo (BoxLo (BoxLo startD)))) (BoxHi (BoxLo (BoxLo (BoxHi startd)))) := by
  refine ⟨(.z
    (.x
      (.leaf 0 0 0)
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z
          (.x (.leaf 0 0 0) (.leaf 0 0 0))
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
        (.z
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
          (.x
            (.y (.leaf 0 0 0) (.leaf 0 0 0))
            (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))))), ?_⟩
  decide +kernel

theorem part057 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi startW)))) (BoxHi (BoxLo (BoxLo (BoxLo startD)))) (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.x
    (.leaf 0 0 0)
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part058 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxLo (BoxLo startD)))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
    (.z
      (.leaf 0 0 0)
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part059 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxLo (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y (.leaf 0 0 0) (.leaf 0 0 0))
      (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
    (.x
      (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part060 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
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

theorem part061 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi startW)))) (BoxLo (BoxLo (BoxLo (BoxLo startD)))) (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0))))))
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 10 4 1))
        (.x (.y (.leaf 10 3 1) (.leaf 20 3 1)) (.leaf 20 3 1)))
      (.z
        (.x
          (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
          (.y (.leaf 20 3 1) (.leaf 30 3 1)))
        (.x
          (.y (.leaf 20 3 1) (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 30 3 1)))
          (.leaf 30 3 1))))), ?_⟩
  decide +kernel

theorem part062 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxLo (BoxLo startD)))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 10 3 1) (.leaf 10 4 1)))
      (.x (.y (.z (.leaf 0 0 0) (.leaf 10 3 1)) (.leaf 10 4 1)) (.leaf 10 4 1)))
    (.z
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y
          (.z (.leaf 20 3 1) (.leaf 20 3 1))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
      (.x
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 20 3 1))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 30 3 1))))
        (.y (.leaf 20 3 1) (.leaf 30 3 1))))), ?_⟩
  decide +kernel

theorem part063 :
    Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxLo (BoxLo startD)))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z (.x (.leaf 10 4 1) (.leaf 30 3 1)) (.leaf 20 3 2))
    (.z (.x (.y (.leaf 30 3 1) (.leaf 30 3 1)) (.leaf 30 3 2)) (.leaf 30 4 2))), ?_⟩
  decide +kernel

theorem part064 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxLo (BoxLo startD)))) (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))
    (.z
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y
          (.z (.leaf 0 0 0) (.leaf 0 0 0))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))), ?_⟩
  decide +kernel

theorem part065 :
    Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxLo (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.leaf 0 0 0) (.leaf 0 0 0))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y (.leaf 30 4 1) (.z (.leaf 40 4 1) (.leaf 40 4 1))))
    (.x
      (.y
        (.z (.leaf 30 4 1) (.leaf 30 4 1))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 40 3 1))))
      (.y (.leaf 40 3 1) (.leaf 40 4 1)))), ?_⟩
  decide +kernel

theorem part066 :
    Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 40 4 1)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 40 4 1) (.leaf 40 4 1)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 40 4 1)))
        (.z
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 40 4 1))))
      (.y
        (.z (.x (.leaf 40 4 1) (.leaf 40 3 1)) (.leaf 40 4 1))
        (.z (.x (.leaf 40 4 1) (.leaf 60 3 1)) (.leaf 40 4 1))))), ?_⟩
  decide +kernel

theorem part067 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxLo (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 30 4 1))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 40 4 1)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 30 4 1)))
        (.z
          (.x (.leaf 0 0 0) (.leaf 0 0 0))
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 40 3 1)))))
      (.y (.leaf 30 4 1) (.z (.x (.leaf 40 4 1) (.leaf 40 3 1)) (.leaf 40 4 1))))), ?_⟩
  decide +kernel

theorem part068 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
    (.y
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 40 4 1)))
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 40 4 1) (.leaf 40 4 1)))))), ?_⟩
  decide +kernel

theorem part069 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 40 4 1) (.leaf 40 4 1))))
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x
          (.y (.leaf 0 0 0) (.leaf 0 0 0))
          (.y (.leaf 40 4 1) (.z (.leaf 0 0 0) (.leaf 40 4 1))))))
    (.y
      (.z (.x (.leaf 40 4 2) (.leaf 40 4 1)) (.x (.leaf 40 4 1) (.leaf 40 4 1)))
      (.z
        (.x (.y (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 1))
        (.x (.leaf 40 4 1) (.leaf 40 4 1))))), ?_⟩
  decide +kernel

theorem part070 :
    Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxLo (BoxLo startD)))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.x (.y (.leaf 30 4 1) (.leaf 40 4 1)) (.leaf 40 4 2))
      (.x (.leaf 40 4 2) (.leaf 40 3 3)))
    (.z
      (.x
        (.y
          (.z (.x (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 2))
          (.z (.x (.leaf 40 4 1) (.leaf 40 4 1)) (.x (.leaf 40 4 1) (.leaf 60 3 1))))
        (.leaf 40 4 4))
      (.x (.y (.leaf 40 4 2) (.leaf 40 4 2)) (.leaf 40 4 2)))), ?_⟩
  decide +kernel

theorem part071 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi startW)))) (BoxHi (BoxLo (BoxLo startD))) (BoxLo (BoxLo (BoxLo (BoxHi startd)))) := by
  refine ⟨(.leaf 0 0 0), ?_⟩
  decide +kernel

theorem part072 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi startW)))) (BoxLo (BoxHi (BoxLo (BoxLo startD)))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.x
    (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
    (.y
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x
          (.y (.leaf 0 0 0) (.leaf 0 0 0))
          (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0))))))), ?_⟩
  decide +kernel

theorem part073 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxLo (BoxLo startD)))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.z
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y
          (.z (.leaf 0 0 0) (.leaf 0 0 0))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))), ?_⟩
  decide +kernel

theorem part074 :
    Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y (.leaf 0 0 0) (.leaf 0 0 0))
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
    (.x
      (.y
        (.z (.leaf 0 0 0) (.leaf 0 0 0))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

end Colouring.Sharp.Cover
