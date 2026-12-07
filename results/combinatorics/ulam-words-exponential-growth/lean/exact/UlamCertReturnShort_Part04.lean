import UlamTable

namespace OSP.UlamExact
private def t_ret0 : Table := #[9770919514,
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
1370,
6,
342,
174,
426,
46,
106,
14,
26,
6,
6,
2,
0]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret0_0 : checkRows (rep 0 ++ qshort 0) t_ret0 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret0_4 : checkRows (rep 0 ++ qshort 0) t_ret0 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret0_8 : checkRows (rep 0 ++ qshort 0) t_ret0 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret0_12 : checkRows (rep 0 ++ qshort 0) t_ret0 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret0_16 : checkRows (rep 0 ++ qshort 0) t_ret0 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret0_20 : checkRows (rep 0 ++ qshort 0) t_ret0 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret0_24 : checkRows (rep 0 ++ qshort 0) t_ret0 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret0_28 : checkRows (rep 0 ++ qshort 0) t_ret0 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret0_32 : checkRows (rep 0 ++ qshort 0) t_ret0 32 34=true := by decide +kernel
private theorem rows_ret0 : checkRows (rep 0 ++ qshort 0) t_ret0 0 ((rep 0 ++ qshort 0).length+1)=true :=
  (join_rows (by decide) (by decide) rows_ret0_0 (join_rows (by decide) (by decide) rows_ret0_4 (join_rows (by decide) (by decide) rows_ret0_8 (join_rows (by decide) (by decide) rows_ret0_12 (join_rows (by decide) (by decide) rows_ret0_16 (join_rows (by decide) (by decide) rows_ret0_20 (join_rows (by decide) (by decide) rows_ret0_24 (join_rows (by decide) (by decide) rows_ret0_28 rows_ret0_32))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_ret0 : checkSafe (rep 0 ++ qshort 0) t_ret0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret0_0 : checkPrefRange (rep 0 ++ qshort 0) t_ret0 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret0_8 : checkPrefRange (rep 0 ++ qshort 0) t_ret0 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret0_16 : checkPrefRange (rep 0 ++ qshort 0) t_ret0 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret0_24 : checkPrefRange (rep 0 ++ qshort 0) t_ret0 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret0_32 : checkPrefRange (rep 0 ++ qshort 0) t_ret0 32 34=true := by decide +kernel
private theorem pref_ret0 : checkPrefixes (rep 0 ++ qshort 0) t_ret0 = true := (join_pref (by decide) (by decide) pre_ret0_0 (join_pref (by decide) (by decide) pre_ret0_8 (join_pref (by decide) (by decide) pre_ret0_16 (join_pref (by decide) (by decide) pre_ret0_24 pre_ret0_32))))
def cert_ret0 : Certified (rep 0 ++ qshort 0) := ⟨t_ret0,rows_ret0,safe_ret0,pref_ret0⟩
end OSP.UlamExact
