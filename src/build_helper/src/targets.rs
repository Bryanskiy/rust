// use std::{path::{Path, PathBuf}, process::Command};

// FIXME(#142296): this hack is because there is no reliable way (yet) to determine whether a given
// target supports std. In the long-term, we should try to implement a way to *reliably* determine
// target (std) metadata.
//
// NOTE: this is pulled out to `build_helpers` to share this hack between `bootstrap` and
// `compiletest`.
pub fn target_supports_std(target_tuple: &str) -> bool {
    !(target_tuple.contains("-none")
        || target_tuple.contains("nvptx")
        || target_tuple.contains("switch"))
}

// pub fn query_target_supports_std<P: AsRef<Path>>(rustc: P, target_tuple: &str) -> bool {
//     let mut target_std_support_process = Command::new(rustc.as_ref());
//     target_std_support_process
//         .arg("--print=target-standard-library-support")
//         .arg("-Zunstable-options")
//         .env("RUSTC_BOOTSTRAP", "1");

//     if let Ok(output) = target_std_support_process.output() {
//         if let Ok(std_support) =
//             serde_json::from_slice::<StdSupport<'_>>(&output.stdout)
//         {
//                 return Some(std_support.supported.iter().any(|krate| krate == "std"));
//         }
//     }
//     false
// }
