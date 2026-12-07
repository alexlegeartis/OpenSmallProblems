import UlamTable

namespace OSP.UlamExact
private def t_e30 : Table := #[27487659610,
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
private theorem rows_e30_0 : checkRows (rep 3 ++ branch 3 false) t_e30 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e30_4 : checkRows (rep 3 ++ branch 3 false) t_e30 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e30_8 : checkRows (rep 3 ++ branch 3 false) t_e30 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e30_12 : checkRows (rep 3 ++ branch 3 false) t_e30 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e30_16 : checkRows (rep 3 ++ branch 3 false) t_e30 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e30_20 : checkRows (rep 3 ++ branch 3 false) t_e30 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e30_24 : checkRows (rep 3 ++ branch 3 false) t_e30 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e30_28 : checkRows (rep 3 ++ branch 3 false) t_e30 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e30_32 : checkRows (rep 3 ++ branch 3 false) t_e30 32 36=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e30_36 : checkRows (rep 3 ++ branch 3 false) t_e30 36 37=true := by decide +kernel
private theorem rows_e30 : checkRows (rep 3 ++ branch 3 false) t_e30 0 ((rep 3 ++ branch 3 false).length+1)=true :=
  (join_rows (by decide) (by decide) rows_e30_0 (join_rows (by decide) (by decide) rows_e30_4 (join_rows (by decide) (by decide) rows_e30_8 (join_rows (by decide) (by decide) rows_e30_12 (join_rows (by decide) (by decide) rows_e30_16 (join_rows (by decide) (by decide) rows_e30_20 (join_rows (by decide) (by decide) rows_e30_24 (join_rows (by decide) (by decide) rows_e30_28 (join_rows (by decide) (by decide) rows_e30_32 rows_e30_36)))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_e30 : checkSafe (rep 3 ++ branch 3 false) t_e30 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e30_0 : checkPrefRange (rep 3 ++ branch 3 false) t_e30 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e30_8 : checkPrefRange (rep 3 ++ branch 3 false) t_e30 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e30_16 : checkPrefRange (rep 3 ++ branch 3 false) t_e30 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e30_24 : checkPrefRange (rep 3 ++ branch 3 false) t_e30 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e30_32 : checkPrefRange (rep 3 ++ branch 3 false) t_e30 32 37=true := by decide +kernel
private theorem pref_e30 : checkPrefixes (rep 3 ++ branch 3 false) t_e30 = true := (join_pref (by decide) (by decide) pre_e30_0 (join_pref (by decide) (by decide) pre_e30_8 (join_pref (by decide) (by decide) pre_e30_16 (join_pref (by decide) (by decide) pre_e30_24 pre_e30_32))))
def cert_e30 : Certified (rep 3 ++ branch 3 false) := ⟨t_e30,rows_e30,safe_e30,pref_e30⟩
end OSP.UlamExact
