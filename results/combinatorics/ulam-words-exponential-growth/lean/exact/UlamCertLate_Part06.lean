import UlamTable

namespace OSP.UlamExact
private def t_e50 : Table := #[112581400618586,
86,
46,
362,
14,
90,
6,
22,
14,
1370,
6,
342,
174,
1450,
46,
362,
14,
90,
6,
22,
14,
90,
6,
22,
14,
1370,
6,
342,
174,
1450,
46,
362,
14,
90,
6,
22,
14,
90,
6,
22,
14,
90,
6,
22,
14,
10,
6,
2,
0]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e50_0 : checkRows (rep 5 ++ branch 5 false) t_e50 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e50_4 : checkRows (rep 5 ++ branch 5 false) t_e50 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e50_8 : checkRows (rep 5 ++ branch 5 false) t_e50 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e50_12 : checkRows (rep 5 ++ branch 5 false) t_e50 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e50_16 : checkRows (rep 5 ++ branch 5 false) t_e50 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e50_20 : checkRows (rep 5 ++ branch 5 false) t_e50 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e50_24 : checkRows (rep 5 ++ branch 5 false) t_e50 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e50_28 : checkRows (rep 5 ++ branch 5 false) t_e50 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e50_32 : checkRows (rep 5 ++ branch 5 false) t_e50 32 36=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e50_36 : checkRows (rep 5 ++ branch 5 false) t_e50 36 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e50_40 : checkRows (rep 5 ++ branch 5 false) t_e50 40 44=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e50_44 : checkRows (rep 5 ++ branch 5 false) t_e50 44 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e50_48 : checkRows (rep 5 ++ branch 5 false) t_e50 48 49=true := by decide +kernel
private theorem rows_e50 : checkRows (rep 5 ++ branch 5 false) t_e50 0 ((rep 5 ++ branch 5 false).length+1)=true :=
  (join_rows (by decide) (by decide) rows_e50_0 (join_rows (by decide) (by decide) rows_e50_4 (join_rows (by decide) (by decide) rows_e50_8 (join_rows (by decide) (by decide) rows_e50_12 (join_rows (by decide) (by decide) rows_e50_16 (join_rows (by decide) (by decide) rows_e50_20 (join_rows (by decide) (by decide) rows_e50_24 (join_rows (by decide) (by decide) rows_e50_28 (join_rows (by decide) (by decide) rows_e50_32 (join_rows (by decide) (by decide) rows_e50_36 (join_rows (by decide) (by decide) rows_e50_40 (join_rows (by decide) (by decide) rows_e50_44 rows_e50_48))))))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_e50 : checkSafe (rep 5 ++ branch 5 false) t_e50 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e50_0 : checkPrefRange (rep 5 ++ branch 5 false) t_e50 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e50_8 : checkPrefRange (rep 5 ++ branch 5 false) t_e50 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e50_16 : checkPrefRange (rep 5 ++ branch 5 false) t_e50 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e50_24 : checkPrefRange (rep 5 ++ branch 5 false) t_e50 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e50_32 : checkPrefRange (rep 5 ++ branch 5 false) t_e50 32 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e50_40 : checkPrefRange (rep 5 ++ branch 5 false) t_e50 40 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e50_48 : checkPrefRange (rep 5 ++ branch 5 false) t_e50 48 49=true := by decide +kernel
private theorem pref_e50 : checkPrefixes (rep 5 ++ branch 5 false) t_e50 = true := (join_pref (by decide) (by decide) pre_e50_0 (join_pref (by decide) (by decide) pre_e50_8 (join_pref (by decide) (by decide) pre_e50_16 (join_pref (by decide) (by decide) pre_e50_24 (join_pref (by decide) (by decide) pre_e50_32 (join_pref (by decide) (by decide) pre_e50_40 pre_e50_48))))))
def cert_e50 : Certified (rep 5 ++ branch 5 false) := ⟨t_e50,rows_e50,safe_e50,pref_e50⟩
end OSP.UlamExact
